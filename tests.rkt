#lang racket

;; CS 441 Fall 2026 - Program 2: Recursive Descent Parser
;; Starter implementation based on the supplied assignment grammar.
;; Run: racket parser.rkt [optional-source-file]
;;
;; AST convention: nodes are ordinary Racket lists whose first element is a tag.
;; Every token carries its source line so syntax errors can report a line number.

(provide tokenize parse-source parse-file parse-tokens
         (struct-out token))

(struct token (kind value line) #:transparent)

;; ---------------------------------------------------------------------------
;; Lexer
;; ---------------------------------------------------------------------------

(define (letter? c)
  (or (char-alphabetic? c) (char=? c #\_)))

(define (digit? c) (char-numeric? c))

(define (alphanumeric? c)
  (or (letter? c) (digit? c)))

(define (tokenize source)
  (define n (string-length source))
  (define i 0)
  (define line 1)
  (define result '())

  (define (at? offset ch)
    (and (< (+ i offset) n)
         (char=? (string-ref source (+ i offset)) ch)))

  (define (advance!)
    (define c (string-ref source i))
    (set! i (add1 i))
    (when (char=? c #\newline) (set! line (add1 line)))
    c)

  (define (emit! kind value start-line)
    (set! result (cons (token kind value start-line) result)))

  (define (scan-while predicate)
    (define start i)
    (let loop ()
      (when (and (< i n) (predicate (string-ref source i)))
        (advance!)
        (loop)))
    (substring source start i))

  (let loop ()
    (cond
      [(>= i n)
       (reverse (cons (token 'EOF 'EOF line) result))]
      [(char-whitespace? (string-ref source i))
       (advance!)
       (loop)]
      ;; Comments begin with -- and continue through (but not including) newline.
      [(and (at? 0 #\-) (at? 1 #\-))
       (let skip ()
         (when (and (< i n) (not (char=? (string-ref source i) #\newline)))
           (advance!)
           (skip)))
       (loop)]
      [else
       (define start-line line)
       (define c (string-ref source i))
       (cond
         [(letter? c)
          (define word (scan-while alphanumeric?))
          ;; All words remain WORD tokens. The parser decides whether a word
          ;; is acting as a keyword or an identifier in its current context.
          (emit! 'WORD word start-line)
          (loop)]
         [(digit? c)
          (define whole (scan-while digit?))
          (if (and (< i n)
                   (char=? (string-ref source i) #\.)
                   (< (add1 i) n)
                   (digit? (string-ref source (add1 i))))
              (begin
                (advance!)
                (let ([fraction (scan-while digit?)])
                  (emit! 'REAL (string->number (string-append whole "." fraction))
                         start-line)))
              (emit! 'INT (string->number whole) start-line))
          (loop)]
         [(char=? c #\`)
          (advance!)
          (define start i)
          (let find-end ()
            (cond
              [(>= i n)
               (error 'tokenize "Syntax error on line ~a: unterminated string literal." start-line)]
              [(char=? (string-ref source i) #\`)
               (define value (substring source start i))
               (advance!)
               (emit! 'STRING value start-line)]
              [else (advance!) (find-end)]))
          (loop)]
         [else
          (define two (and (< (add1 i) n)
                           (substring source i (+ i 2))))
          (cond
            [(member two '("=>" "==" "/=" "<=" ">="))
             (advance!) (advance!)
             (emit! 'SYMBOL two start-line)]
            [(member c '(#\{ #\} #\( #\) #\[ #\] #\, #\; #\: #\+ #\- #\* #\/ #\< #\> #\~ #\=))
             (advance!)
             (emit! 'SYMBOL (string c) start-line)]
            [else
             (error 'tokenize "Syntax error on line ~a: unexpected character ~a"
                    start-line c)])
          (loop)])])))

;; ---------------------------------------------------------------------------
;; Recursive-descent parser
;; ---------------------------------------------------------------------------

(struct parser-state (tokens [position #:mutable]) #:transparent)

(define (current-token p)
  (list-ref (parser-state-tokens p) (parser-state-position p)))

(define (peek-value p)
  (token-value (current-token p)))

(define (peek-kind p)
  (token-kind (current-token p)))

(define (advance-token! p)
  (define t (current-token p))
  (unless (eq? (token-kind t) 'EOF)
    (set-parser-state-position! p (add1 (parser-state-position p))))
  t)

(define (syntax-error p [message "unexpected token"])
  (define t (current-token p))
  (error 'parse-source "Syntax error on line ~a: ~a (~a)"
         (token-line t) message (token-value t)))

(define (accept-value! p value)
  (if (equal? (peek-value p) value)
      (advance-token! p)
      #f))

(define (expect-value! p value)
  (or (accept-value! p value)
      (syntax-error p (format "expected '~a'" value))))

(define (expect-word! p)
  (if (eq? (peek-kind p) 'WORD)
      (token-value (advance-token! p))
      (syntax-error p "expected identifier")))

(define (word? p value)
  (and (eq? (peek-kind p) 'WORD) (equal? (peek-value p) value)))

(define (parse-type p)
  (define v (peek-value p))
  (if (and (eq? (peek-kind p) 'WORD)
           (member v '("int" "real" "bool" "string")))
      (begin (advance-token! p) (string->symbol v))
      (syntax-error p "expected type (int, real, bool, or string)")))

(define (parse-identifier-list p)
  (let loop ([names (list (expect-word! p))])
    (if (accept-value! p ",")
        (loop (append names (list (expect-word! p))))
        names)))

(define (parse-var-declaration p)
  (expect-value! p "decl")
  (let* ([names (parse-identifier-list p)])
    (expect-value! p "as")
    (let ([type-name (parse-type p)])
      (expect-value! p ";")
      (list 'var-decl names type-name))))

(define (parse-formal-params p)
  (expect-value! p "(")
  (if (accept-value! p ")")
      '()
      (let loop ([params '()])
        (define name (expect-word! p))
        ;; Accept both `a: int` and `a as int`.
        (unless (accept-value! p ":")
          (expect-value! p "as"))
        (define type-name (parse-type p))
        (define next (append params (list (list name type-name))))
        (if (accept-value! p ",")
            (loop next)
            (begin (expect-value! p ")") next)))))

(define (parse-procedure p)
  (expect-value! p "routine")
  (let* ([name (expect-word! p)]
         [params (parse-formal-params p)])
    ;; 'returns' is recognized structurally here, not by the lexer.
    (expect-value! p "returns")
    (let ([return-type (parse-type p)])
      (expect-value! p "{")
      (let-values ([(vars routines) (parse-declarations p)])
        (let ([statements (parse-statement-list p)])
          (expect-value! p "}")
          (list 'routine name params return-type vars routines statements))))))

(define (parse-declarations p)
  ;; Grammar requires variable declarations before routine declarations.
  (define vars
    (let loop ([acc '()])
      (if (word? p "decl")
          (loop (append acc (list (parse-var-declaration p))))
          acc)))
  (define routines
    (let loop ([acc '()])
      (if (word? p "routine")
          (loop (append acc (list (parse-procedure p))))
          acc)))
  (values vars routines))

(define (parse-program p)
  ;; The parser is entered at the first meaningful token. This is the only
  ;; position where 'program' introduces the program header.
  (expect-value! p "program")
  (let ([name (expect-word! p)])
    (expect-value! p "{")
    (let-values ([(vars routines) (parse-declarations p)])
      (let ([statements (parse-statement-list p)])
        (expect-value! p "}")
        (unless (eq? (peek-kind p) 'EOF)
          (syntax-error p "extra input after program"))
        (list 'program name vars routines statements)))))

;; Statements

(define (parse-statement-list p)
  (let loop ([statements '()])
    (cond
      [(equal? (peek-value p) "}")
       statements]
      [(eq? (peek-kind p) 'EOF)
       (syntax-error p "expected '}' before end of file")]
      [else
       ;; A semicolon terminates every statement. Consecutive semicolons
       ;; represent empty statements.
       (if (equal? (peek-value p) ";")
           (begin
             (advance-token! p)
             (loop (append statements (list '(empty)))))
           (let ([stmt (parse-statement p)])
             (expect-value! p ";")
             (loop (append statements (list stmt)))))])))

(define (parse-statement p)
  (cond
    [(word? p "choose") (parse-conditional p)]
    [(word? p "loop") (parse-loop p)]
    [(word? p "invoke") (parse-call p)]
    [(word? p "yield") (advance-token! p)
                        (list 'yield (parse-expression p))]
    ;; A declaration keyword at statement position is not an identifier.
    [(word? p "decl") (syntax-error p "'decl' is only valid in a declaration section")]
    [else (parse-assignment p)]))

(define (parse-assignment p)
  (let ([expr (parse-expression p)])
    (expect-value! p "=>")
    (let ([target (expect-word! p)])
      (list 'assign expr target))))

(define (parse-call p)
  (expect-value! p "invoke")
  (let* ([name (expect-word! p)]
         [args (parse-actual-params p)])
    ;; The sample program uses invoke routine(args) => destination, although
    ;; the printed call_stmt production omits this suffix. Support both forms.
    (if (accept-value! p "=>")
        (list 'call-assign name args (expect-word! p))
        (list 'call name args))))

(define (parse-actual-params p)
  (expect-value! p "(")
  (if (accept-value! p ")")
      '()
      (let loop ([args (list (parse-expression p))])
        (if (accept-value! p ",")
            (loop (append args (list (parse-expression p))))
            (begin (expect-value! p ")") args)))))

(define (parse-conditional p)
  (expect-value! p "choose")
  (expect-value! p "[")
  (let ([condition (parse-expression p)])
    (expect-value! p "]")
    ;; 'match' is only structural immediately after the choose condition.
    (expect-value! p "match")
    (expect-value! p "{")
    (let ([consequent (parse-statement-list p)])
      (expect-value! p "}")
      (if (accept-value! p "otherwise")
          (begin
            (expect-value! p "{")
            (let ([alternative (parse-statement-list p)])
              (expect-value! p "}")
              (list 'choose condition consequent alternative)))
          (list 'choose condition consequent #f)))))

(define (parse-loop p)
  (expect-value! p "loop")
  ;; 'until' is structural only immediately after 'loop'.
  (expect-value! p "until")
  (expect-value! p "[")
  (let ([condition (parse-expression p)])
    (expect-value! p "]")
    ;; 'do' is structural immediately after the loop condition's closing ']'.
    (expect-value! p "do")
    (expect-value! p "{")
    (let ([body (parse-statement-list p)])
      (expect-value! p "}")
      (list 'loop-until condition body))))

;; Expressions. The grammar is right-recursive, so these functions preserve
;; the grammar's associativity: a + b + c becomes (+ a (+ b c)).
(define (parse-expression p)
  (define left (parse-simple-expression p))
  (if (member (peek-value p) '("==" "/=" "<" "<=" ">" ">="))
      (let ([op (string->symbol (token-value (advance-token! p)))]
            [right (parse-simple-expression p)])
        (list op left right))
      left))

(define (parse-simple-expression p)
  (define left (parse-term p))
  (if (member (peek-value p) '("+" "-" "or" "~"))
      (let ([op-token (advance-token! p)])
        (list (string->symbol (token-value op-token))
              left
              (parse-simple-expression p)))
      left))

(define (parse-term p)
  (define left (parse-factor p))
  (if (member (peek-value p) '("*" "/" "and"))
      (let ([op-token (advance-token! p)])
        (list (string->symbol (token-value op-token))
              left
              (parse-term p)))
      left))

(define (parse-factor p)
  (cond
    [(accept-value! p "(")
     (define expr (parse-expression p))
     (expect-value! p ")")
     expr]
    [(word? p "not")
     (advance-token! p)
     (list 'not (parse-factor p))]
    [(and (eq? (peek-kind p) 'WORD)
          (member (peek-value p) '("yes" "no" "maybe")))
     (string->symbol (token-value (advance-token! p)))]
    [(eq? (peek-kind p) 'INT)
     (token-value (advance-token! p))]
    [(eq? (peek-kind p) 'REAL)
     (token-value (advance-token! p))]
    [(eq? (peek-kind p) 'STRING)
     (list 'string (token-value (advance-token! p)))]
    [(eq? (peek-kind p) 'WORD)
     ;; Context-sensitive words such as match, until, do, returns, and
     ;; program are ordinary identifiers when parsed as expression factors.
     (list 'id (token-value (advance-token! p)))]
    [else (syntax-error p "expected expression factor")]))

(define (parse-tokens tokens)
  (parse-program (parser-state tokens 0)))

(define (parse-source source)
  (with-handlers ([exn:fail? (lambda (e) (string-append (exn-message e)))])
    (parse-tokens (tokenize source))))

(define (parse-file path)
  (parse-source (file->string path)))

;; Required assignment labels. These names are deliberately included in a
;; harmless metadata value so the labels appear in the submitted source.
(define required-labels '(kenobi skywalker vader organa palpatine))

(module+ main
  (define args (current-command-line-arguments))
  (define source
    (if (> (vector-length args) 0)
        (file->string (vector-ref args 0))
        (port->string (current-input-port))))
  (displayln (parse-source source)))
