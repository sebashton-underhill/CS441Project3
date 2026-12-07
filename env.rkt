#lang racket

;; ============================================================
;; CS 441 - Fall 2026
;; Program 3 - Environments
;; ============================================================
;;
;; An environment is a LIST OF FRAMES, innermost (local) first and
;; global last.  Each frame is an immutable hash from identifier
;; strings to values.
;;
;; Because a new activation frame is pushed onto the routine's
;; DEFINING environment (not the caller's), the list is a static
;; (lexical) chain, not a dynamic call stack.
;;
;; Routine definitions live in the frame where they were declared,
;; under a key of the form (routine . "name").  Those keys are pairs,
;; so they can never collide with variable names (strings).

(provide env-has? env-ref env-assign env-push env-pop
         routine-key visible-bindings)

;; Program 1 tests pass a bare hash as the environment; treat it as
;; a single global frame so the evaluator keeps working with both.
(define (frames-of env)
  (if (hash? env) (list env) env))

(define (routine-key name)
  (cons 'routine name))

;; Does any frame bind this identifier?
(define (env-has? env id)
  (for/or ([frame (in-list (frames-of env))])
    (hash-has-key? frame id)))

;; Look up an identifier, scanning local -> global.
;; Returns `default` ('maybe) when the identifier is unbound.
(define (env-ref env id [default 'maybe])
  (let loop ([frames (frames-of env)])
    (cond
      [(null? frames) default]
      [(hash-has-key? (car frames) id) (hash-ref (car frames) id)]
      [else (loop (cdr frames))])))

;; Assign with =>.
;;  - If the identifier exists in some frame, update the INNERMOST
;;    frame that has it.
;;  - Otherwise create a local binding in the innermost frame.
;; Returns a new environment; the old one is untouched.
(define (env-assign env id value)
  (define frames (frames-of env))
  (cond
    [(null? frames) (list (hash id value))]
    [(env-has? frames id) (update-existing frames id value)]
    [else (cons (hash-set (car frames) id value) (cdr frames))]))

(define (update-existing frames id value)
  (if (hash-has-key? (car frames) id)
      (cons (hash-set (car frames) id value) (cdr frames))
      (cons (car frames) (update-existing (cdr frames) id value))))

(define (env-push env frame) (cons frame env))
(define (env-pop env) (cdr env))

;; Variables of one frame as a sorted association list, with routine
;; definitions filtered out.  Handy for tests and printing.
(define (visible-bindings frame)
  (sort (for/list ([(key value) (in-hash frame)]
                   #:when (string? key))
          (cons key value))
        string<?
        #:key car))
