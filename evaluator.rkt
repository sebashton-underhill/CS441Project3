#lang racket

;; ============================================================
;; CS 441 - Fall 2026
;; Program 1 (carried into Program 3) - The Expression Evaluator
;; ============================================================
;;
;; Changes from Program 1:
;;   * Variable lookup goes through env.rkt, so `env` may be a list
;;     of frames (or a single hash, as in the Program 1 tests).
;;   * Fixed the match* clause in eval-step (patterns are now grouped).
;;
;; eval-expr never modifies the environment.

(require "env.rkt")

(provide eval-expr eval-step)

;; ------------------------------------------------------------
;; Three-valued logic (Kleene)
;; ------------------------------------------------------------

(define (three-value? value)
  (or (equal? value 'yes)
      (equal? value 'no)
      (equal? value 'maybe)))

(define (three-not value)
  (cond
    [(equal? value 'yes) 'no]
    [(equal? value 'no) 'yes]
    [else 'maybe]))

(define (three-and left right)
  (cond
    [(or (equal? left 'no) (equal? right 'no)) 'no]       ; 'no dominates AND
    [(or (equal? left 'maybe) (equal? right 'maybe)) 'maybe]
    [else 'yes]))

(define (three-or left right)
  (cond
    [(or (equal? left 'yes) (equal? right 'yes)) 'yes]    ; 'yes dominates OR
    [(or (equal? left 'maybe) (equal? right 'maybe)) 'maybe]
    [else 'no]))

;; ------------------------------------------------------------
;; AST helper
;; ------------------------------------------------------------

(define (lit value)
  `(lit ,value))

;; ------------------------------------------------------------
;; Apply a binary operation to already-evaluated values.
;; Returns an AST literal.  Type mismatches, division by zero,
;; and unknown operators all become 'maybe.
;; ------------------------------------------------------------

(define (apply-binary-op op left right)
  (cond

    [(member op '("+" "-" "*"))
     (if (and (number? left) (number? right))
         (lit
          (cond
            [(equal? op "+") (+ left right)]
            [(equal? op "-") (- left right)]
            [else (* left right)]))
         (lit 'maybe))]

    [(equal? op "/")
     (if (and (number? left)
              (number? right)
              (not (zero? right)))
         (lit (/ left right))
         (lit 'maybe))]

    [(equal? op "~")
     (if (and (string? left) (string? right))
         (lit (string-append left right))
         (lit 'maybe))]

    [(equal? op "==")
     (cond
       [(and (number? left) (number? right))
        (lit (if (= left right) 'yes 'no))]
       [(and (string? left) (string? right))
        (lit (if (string=? left right) 'yes 'no))]
       [else (lit 'maybe)])]

    [(equal? op "/=")
     (cond
       [(and (number? left) (number? right))
        (lit (if (= left right) 'no 'yes))]
       [(and (string? left) (string? right))
        (lit (if (string=? left right) 'no 'yes))]
       [else (lit 'maybe)])]

    [(member op '("<" "<=" ">" ">="))
     (cond
       [(and (number? left) (number? right))
        (lit
         (if (cond
               [(equal? op "<")  (< left right)]
               [(equal? op "<=") (<= left right)]
               [(equal? op ">")  (> left right)]
               [else             (>= left right)])
             'yes
             'no))]
       [(and (string? left) (string? right))
        (lit
         (if (cond
               [(equal? op "<")  (string<? left right)]
               [(equal? op "<=") (string<=? left right)]
               [(equal? op ">")  (string>? left right)]
               [else             (string>=? left right)])
             'yes
             'no))]
       [else (lit 'maybe)])]

    [(equal? op "and")
     (if (and (three-value? left) (three-value? right))
         (lit (three-and left right))
         (lit 'maybe))]

    [(equal? op "or")
     (if (and (three-value? left) (three-value? right))
         (lit (three-or left right))
         (lit 'maybe))]

    [else (lit 'maybe)]))

;; ------------------------------------------------------------
;; Helpers for algebraic simplification.  Numeric identities are
;; only applied when the operand is known to be numeric (or 'maybe
;; for the identities that can safely preserve it).
;; ------------------------------------------------------------

(define (numeric? expr env)
  (match (eval-expr expr env)
    [`(lit ,value) (number? value)]
    [_ #f]))

(define (numeric-or-unknown? expr env)
  (match (eval-expr expr env)
    [`(lit ,value)
     (or (number? value)
         (equal? value 'maybe))]
    [_ #f]))

;;   x + 0 -> x      0 + x -> x      x - 0 -> x      x - x -> 0
;;   x * 1 -> x      1 * x -> x      x * 0 -> 0      0 * x -> 0
;; x - x -> 0 requires x to be known numeric: maybe - maybe stays maybe.
(define (simplify-binary-op op left right env)
  (define (num-or-unk? expr) (numeric-or-unknown? expr env))
  (define (num? expr) (numeric? expr env))

  (cond
    [(and (equal? op "+") (equal? right '(lit 0)) (num-or-unk? left)) left]
    [(and (equal? op "+") (equal? left '(lit 0)) (num-or-unk? right)) right]
    [(and (equal? op "-") (equal? right '(lit 0)) (num-or-unk? left)) left]
    [(and (equal? op "-") (equal? left right) (num? left)) '(lit 0)]
    [(and (equal? op "*") (equal? right '(lit 1)) (num-or-unk? left)) left]
    [(and (equal? op "*") (equal? left '(lit 1)) (num-or-unk? right)) right]
    [(and (equal? op "*") (equal? right '(lit 0)) (num-or-unk? left)) '(lit 0)]
    [(and (equal? op "*") (equal? left '(lit 0)) (num-or-unk? right)) '(lit 0)]
    [else #f]))

;; ------------------------------------------------------------
;; One evaluation step.  Result is still an AST.
;; ------------------------------------------------------------

(define (eval-step expr env)
  (match expr

    [`(lit ,value) expr]

    ;; Bound variable -> its value; unbound -> 'maybe.
    [`(var ,id)
     (if (env-has? env id)
         (lit (env-ref env id))
         (lit 'maybe))]

    [`(not ,subexpr)
     (match (eval-expr subexpr env)
       [`(lit ,value) (lit (three-not value))]
       [_ (lit 'maybe)])]

    [`(binary-op ,op ,left ,right)
     (let ([simplified (simplify-binary-op op left right env)])
       (if simplified
           simplified
           (match* ((eval-expr left env)
                    (eval-expr right env))
             [(`(lit ,left-value) `(lit ,right-value))
              (apply-binary-op op left-value right-value)]
             [(_ _) (lit 'maybe)])))]

    ;; Invalid AST: degrade instead of crashing.
    [_ (lit 'maybe)]))

;; ------------------------------------------------------------
;; Main evaluator: step until a fixed point is reached.
;; ------------------------------------------------------------

(define (eval-expr expr env)
  (let ([result (eval-step expr env)])
    (if (equal? result expr)
        result
        (eval-expr result env))))
