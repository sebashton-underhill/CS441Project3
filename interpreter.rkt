#lang racket

;; ============================================================
;; CS 441 - Fall 2026
;; Program 3 - The Interpreter
;; ============================================================
;;
;; Two engines:
;;   eval-expr      (evaluator.rkt)  expressions -> (lit value), never
;;                                   touches the environment
;;   interpret-stmt (this file)      statements -> a tagged signal:
;;                                     (next env)
;;                                     (yielded value env)
;;
;; The environment is a list of frames (see env.rkt): a static chain,
;; innermost first.  Calling a routine pushes a fresh frame onto the
;; routine's DEFINING chain (the lexical anchor), not onto the caller.

(require "env.rkt" "evaluator.rkt" "parser.rkt")

(provide interpret-stmt interpret-block run-program run-source
         convert-expr)

;; ------------------------------------------------------------
;; Parser AST -> evaluator AST
;;
;; The Program 2 parser emits  5, (id "x"), (string "s"), (+ a b), ...
;; The Program 1 evaluator expects (lit 5), (var "x"), (lit "s"),
;; (binary-op "+" a b), ...  This function bridges the two.
;; Anything unrecognised becomes (lit maybe), never a crash.
;; ------------------------------------------------------------

(define binary-operators
  '(+ - * / ~ == /= < <= > >= and or))

(define (convert-expr node)
  (match node
    [(? number?) `(lit ,node)]
    [(or 'yes 'no 'maybe) `(lit ,node)]
    [(list 'string s) `(lit ,s)]
    [(list 'id name) `(var ,name)]
    [(list 'not e) `(not ,(convert-expr e))]
    [(list (? symbol? op) l r)
     #:when (memq op binary-operators)
     `(binary-op ,(symbol->string op) ,(convert-expr l) ,(convert-expr r))]
    [_ '(lit maybe)]))

;; Evaluate a parser-AST expression all the way down to a plain value.
(define (eval-value expr env)
  (match (eval-expr (convert-expr expr) env)
    [`(lit ,value) value]
    [_ 'maybe]))

;; ------------------------------------------------------------
;; Execution signals
;; ------------------------------------------------------------

(define (next env) (list 'next env))
(define (yielded value env) (list 'yielded value env))

;; ------------------------------------------------------------
;; Frames and routine lookup
;; ------------------------------------------------------------

;; Build one activation (or global) frame.
;;   declared variables -> 'maybe (uninitialised = unknown)
;;   parameters         -> the frozen argument values
;;   nested routines    -> stored under routine-key
(define (build-frame params args vars routines)
  (define with-vars
    (for*/fold ([frame (hash)])
               ([decl (in-list vars)]
                [name (in-list (second decl))])
      (hash-set frame name 'maybe)))
  (define with-params
    (for/fold ([frame with-vars])
              ([param (in-list params)]
               [arg (in-list args)])
      (hash-set frame (first param) arg)))
  (for/fold ([frame with-params])
            ([routine (in-list routines)])
    (hash-set frame (routine-key (second routine)) routine)))

;; Find a routine by name, scanning local -> global.
;; Returns (cons routine-ast defining-env) or #f.  The defining-env
;; is the chain starting at the frame that declared the routine; it is
;; always a suffix of the caller's chain.
(define (lookup-routine env name)
  (let loop ([chain env])
    (cond
      [(null? chain) #f]
      [(hash-has-key? (car chain) (routine-key name))
       (cons (hash-ref (car chain) (routine-key name)) chain)]
      [else (loop (cdr chain))])))

;; ------------------------------------------------------------
;; Routine invocation
;;
;; 1. Argument freeze: evaluate args in the CALLER's env (eager).
;; 2. Activation: new frame = params + locals + nested routines.
;; 3. Lexical anchor: push it onto the defining chain.
;; 4. Run the body; a yield hands back its value, falling off the end
;;    gives 'maybe.
;; 5. Pop the frame.  Writes the routine made to outer variables live
;;    in the rest of the defining chain, so splice that updated chain
;;    back under the caller's own local frames.
;;
;; Returns two values: the result value and the caller's new env.
;; An unknown routine or wrong argument count yields 'maybe and
;; leaves the env unchanged.
;; ------------------------------------------------------------

(define (call-routine name arg-exprs env)
  (define found (lookup-routine env name))
  (define args (map (lambda (arg) (eval-value arg env)) arg-exprs))
  (match found
    [(cons (list 'routine _ params _ vars routines body) defining-env)
     #:when (= (length params) (length args))
     (define frame (build-frame params args vars routines))
     (define outcome
       (interpret-block body (env-push defining-env frame)))
     (define-values (value final-env)
       (match outcome
         [(list 'next e) (values 'maybe e)]
         [(list 'yielded v e) (values v e)]))
     (define restored-chain (env-pop final-env))
     (define caller-locals
       (take env (- (length env) (length defining-env))))
     (values value (append caller-locals restored-chain))]
    [_ (values 'maybe env)]))

;; ------------------------------------------------------------
;; Statement runner
;; ------------------------------------------------------------

(define (interpret-stmt stmt env)
  (match stmt

    [(list 'empty) (next env)]

    ;; <expr> => id.  A 'maybe result overwrites the target.
    [(list 'assign expr target)
     (next (env-assign env target (eval-value expr env)))]

    ;; yield stops the enclosing routine and carries a value upward.
    [(list 'yield expr)
     (yielded (eval-value expr env) env)]

    ;; 'yes -> match block; 'no -> otherwise block (if any);
    ;; 'maybe (or anything else) -> do nothing.
    [(list 'choose guard then-block else-block)
     (match (eval-value guard env)
       ['yes (interpret-block then-block env)]
       ['no (if else-block
                (interpret-block else-block env)
                (next env))]
       [_ (next env)])]

    [(list 'loop-until guard body)
     (run-loop guard body env)]

    [(list 'call name args)
     (define-values (ignored new-env) (call-routine name args env))
     (next new-env)]

    [(list 'call-assign name args dest)
     (define-values (value new-env) (call-routine name args env))
     (next (env-assign new-env dest value))]

    ;; Unknown statement: skip it rather than crash.
    [_ (next env)]))

;; Run statements in order.  A yield signal is passed straight up, so it
;; bubbles out of nested choose/loop blocks with its env intact.
(define (interpret-block stmts env)
  (if (null? stmts)
      (next env)
      (match (interpret-stmt (car stmts) env)
        [(list 'next env2) (interpret-block (cdr stmts) env2)]
        [signal signal])))

;; Guard is checked before every iteration:
;;   'yes -> stop     'no -> run body, then re-check     'maybe -> stop
(define (run-loop guard body env)
  (match (eval-value guard env)
    ['no
     (match (interpret-block body env)
       [(list 'next env2) (run-loop guard body env2)]
       [signal signal])]
    [_ (next env)]))

;; ------------------------------------------------------------
;; Whole programs
;; ------------------------------------------------------------

;; Returns the final environment (a list holding the global frame).
(define (run-program ast)
  (match ast
    [(list 'program _ vars routines statements)
     (define global-frame (build-frame '() '() vars routines))
     (match (interpret-block statements (list global-frame))
       [(list 'next env) env]
       [(list 'yielded _ env) env])]
    [_ (error "run-program: not a program AST")]))

(define (run-source source)
  (define ast (parse-source source))
  (if (string? ast)
      (error ast)          ; parse-source returns its error message as a string
      (run-program ast)))

;; Optional: racket interpreter.rkt program.txt
(module+ main
  (define args (current-command-line-arguments))
  (define source
    (if (> (vector-length args) 0)
        (file->string (vector-ref args 0))
        (port->string (current-input-port))))
  (define env (run-source source))
  (for ([binding (in-list (visible-bindings (last env)))])
    (printf "~a = ~s\n" (car binding) (cdr binding))))
