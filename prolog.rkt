#lang racket

;; ------------------------------------------------------------
;; PART 1: VARIABLES
;; ------------------------------------------------------------

;; Let's start by defining a logic variable! This can be filled
;; in later. Variables have: 
;; `name`, which is just for printing, say ?x
;; `id`, which makes every variable *unique*; two different ?x blanks
;; (e.g. from two different uses of the same rule) never get
;; confused with each other.

(struct var (name id) #:transparent)

;; We need a counter to hand out unique ids...
(define counter 0)

;; This lets us create a brand new variable that is uniquely distinct
;; from all other variables, using what we know above.
(define (new-var name)
  (set! counter (add1 counter))
  (var name counter))

;; In Prolog, variables are written as symbols, such that they
;; start with a question mark, like ?x or ?who
(define (is-var-symbol? x)
  (and (symbol? x) ; x *must* be a symbol!
       (char=? (string-ref (symbol->string x) 0) #\?)))

;; We can now define variables! BUT...

;; What if we want to use a term multiple times within one rule?
;; For example, something like append calls itself, and we want the
;; inner call's ?x to be different from the outer ?x.

;; Let's make a way to make a fresh copy of a term for just ONE use
;; of a rule.
(define (rename-term t env)
  (cond [(is-var-symbol? t) (hash-ref! env t (λ () (new-var t)))]
        [(pair? t) (cons (rename-term (car t) env)
                         (rename-term (cdr t) env))]
        [else t]))

;; ------------------------------------------------------------
;; PART 2: THE SUBSTITUTION AND WALK
;; ------------------------------------------------------------

;; Now we need a place to write down what each blank currently
;; equals. We'll call it the substitution, `s`. It is an
;; *immutable* hash table: var -> value, like {?who -> bob}.
;; "Immutable" means adding to it gives us a NEW table and leaves
;; the old one alone. That is what will make backtracking easy later:
;; to undo a choice, we just go back to the older table.

;; `walk` looks a term up in the substitution. If t is a blank that
;; has been filled in, we follow it until we reach something that
;; isn't a filled-in blank.
;; Example: with {?a -> ?b, ?b -> 5}, (walk ?a s) is 5.
(define (walk t s)
  (cond [(and (var? t) (hash-has-key? s t))
         (walk (hash-ref s t) s)]
        [else t]))

;; `deep-walk` is like walk, but it also looks INSIDE lists, so
;; every filled-in blank in the whole term gets replaced.
;; We'll use it to show final answers.
(define (deep-walk t s)
  (let ([t (walk t s)])
    (cond [(pair? t)
           (cons (deep-walk (car t) s)
                 (deep-walk (cdr t) s))]
          [else t])))

;; ------------------------------------------------------------
;; PART 3: UNIFICATION
;; ------------------------------------------------------------

;; Unification means: "try to make two terms equal by filling in
;; blanks". It is the heart of Prolog.
;;   (parent tom ?who) with (parent tom bob)  => works, ?who = bob
;;   (parent tom ?who) with (parent ann bob)  => fails, tom != ann

;; Real Prolog does NOT check whether a blank is being set to
;; something that contains that same blank (like ?x = (f ?x)),
;; because the check is slow. We make it a switch, off by default.
(define occurs-check? (make-parameter #f))

;; Does the blank v appear anywhere inside the term t?
(define (occurs? v t s)
  (let ([t (walk t s)])
    (cond [(var? t) (equal? v t)]
          [(pair? t)
           (or (occurs? v (car t) s)
               (occurs? v (cdr t) s))]
          [else #f])))

;; Write down "blank v equals term t" in the substitution.
;; Gives back the new substitution, or #f if the occurs check is on
;; and says this would make an infinite term.
(define (bind v t s)
  (cond [(and (occurs-check?) (occurs? v t s)) #f]
        [else (hash-set s v t)]))

;; Try to unify a and b, given what we already know (s).
;; Gives back a new substitution on success, or #f on failure.
(define (unify a b s)
  ;; First, look both sides up in case they're already filled in.
  (let ([a (walk a s)]
        [b (walk b s)])
    (cond
      ;; They are already the same thing: nothing new to write down.
      [(equal? a b) s]
      ;; a is an empty blank: fill it in with b.
      [(var? a) (bind a b s)]
      ;; b is an empty blank: fill it in with a.
      [(var? b) (bind b a s)]
      ;; Both are pairs: unify the first parts, THEN unify the
      ;; rest using whatever we learned from the first parts.
      [(and (pair? a) (pair? b))
       (let ([s-after-first (unify (car a) (car b) s)])
         (cond [(not s-after-first) #f]
               [else (unify (cdr a) (cdr b) s-after-first)]))]
      ;; Anything else (like 1 vs 2) can't be made equal.
      [else #f])))

;; ------------------------------------------------------------
;; PART 4: THE DATABASE
;; ------------------------------------------------------------

;; A clause is one fact or rule. It has a head (what it proves) and
;; a body (a list of goals we must prove first).
;; A fact is just a clause whose body is empty.
(struct clause (head body))

;; The database is a list of all the clauses, in the order written.
(define db '())

;; Add one clause to the end of the database.
(define (add-clause! head body)
  (set! db (append db (list (clause head body)))))

;; Empty the database (handy for starting each test fresh).
(define (clear-db!)
  (set! db '()))

;; A nicer way to write clauses:
;;   (<- (parent tom bob))                       a fact
;;   (<- (grandparent ?x ?z) (parent ?x ?y) ...) a rule
;; The quotes keep the text as data instead of running it.
(define-syntax-rule (<- head body ...)
  (add-clause! 'head '(body ...)))

;; Do a goal and a clause head talk about the same predicate?
;; They need the same name (first item) AND the same number of
;; items, so (foo ?a) and (foo ?a ?b) don't get mixed up.
(define (same-predicate? goal head)
  (and (eq? (car goal) (car head))
       (= (length goal) (length head))))

;; Collect the clauses that might help prove a goal.
(define (lookup goal)
  (filter (λ (c) (same-predicate? goal (clause-head c)))
          db))

;; Make a fresh copy of a whole clause (see rename-term!).
;; One shared `env` for the head AND the body, so a blank like ?h
;; stays the same blank across the whole clause.
;; We hand back a pair: (new-head . new-body).
(define (rename-clause c)
  (let* ([env (make-hasheq)]
         [new-head (rename-term (clause-head c) env)]
         [new-body (rename-term (clause-body c) env)])
    (cons new-head new-body)))

;; ------------------------------------------------------------
;; PART 5: BUILT-IN OPERATIONS (arithmetic and comparisons)
;; ------------------------------------------------------------

;; 8 queens needs to do arithmetic (like "is this square on the same
;; diagonal?"), and facts and rules alone can't add numbers. So we
;; add a few goals that the solver handles directly instead of
;; looking them up in the database:
;;   (is ?x (+ 1 2))   work out the math, then unify ?x with 3
;;   (< a b) (> a b) (<= a b) (>= a b)
;;   (=:= a b)         do the two sides have the same value?
;;   (=/= a b)         do the two sides have different values?
;; (Real Prolog writes "not equal" as =\= but in Racket a backslash
;; inside a symbol is an escape character, so we use =/= instead.)

;; Work out the value of an arithmetic expression, such as
;; (+ ?y 1) or (* 2 (- 5 ?x)). Filled-in blanks are looked up first.
;; If we hit a blank that hasn't been filled in, we can't do math
;; with it, so we stop with an error.
(define (eval-arith expr s)
  (let ([e (walk expr s)])
    (cond
      [(number? e) e]
      [(var? e)
       (error 'eval-arith "blank ~a has no value yet" (var-name e))]
      [(and (list? e) (= (length e) 3) (memq (car e) '(+ - *)))
       (let ([left (eval-arith (second e) s)]
             [right (eval-arith (third e) s)])
         (cond [(eq? (car e) '+) (+ left right)]
               [(eq? (car e) '-) (- left right)]
               [else (* left right)]))]
      [else (error 'eval-arith "can't work out: ~a" e)])))

;; The comparison goals, each paired with the Racket function that
;; does the actual comparing.
(define comparison-ops
  (list (cons '<    <)
        (cons '>    >)
        (cons '<=   <=)
        (cons '>=   >=)
        (cons '=:=  =)
        (cons '=/=  (λ (a b) (not (= a b))))))

;; Is this goal one of our built-ins?
(define (builtin? goal)
  (and (pair? goal)
       (or (eq? (car goal) 'is)
           (assq (car goal) comparison-ops))
       #t))

;; Run a built-in goal. Like unify, it gives back a substitution on
;; success (possibly with something new filled in) or #f on failure.
(define (run-builtin goal s)
  (cond
    ;; (is ?x expr): work out expr, then unify ?x with the answer.
    [(eq? (car goal) 'is)
     (let ([value (eval-arith (third goal) s)])
       (unify (second goal) value s))]
    ;; A comparison: work out both sides and compare them.
    ;; Nothing new gets filled in, so on success we hand back the
    ;; same substitution we were given.
    [else
     (let* ([compare (cdr (assq (car goal) comparison-ops))]
            [left (eval-arith (second goal) s)]
            [right (eval-arith (third goal) s)])
       (cond [(compare left right) s]
             [else #f]))]))

;; ------------------------------------------------------------
;; PART 6: THE SOLVER
;; ------------------------------------------------------------

;; The solver passes along two functions ("continuations"):
;;
;;   sk = "success continuation": what to do when we've found a
;;        solution. It is called as (sk s fk).
;;   fk = "failure continuation": what to do when this path is a
;;        dead end, or when we want another answer. It takes no
;;        arguments. Calling it BACKTRACKS.

;; Prove every goal in the list `goals`, one after another.
(define (solve goals s sk fk)
  (cond
    ;; No goals left means everything was proven: a solution!
    [(null? goals) (sk s fk)]
    ;; A built-in (like `is` or `<`): just run it. There is no
    ;; choice to make, so if it fails we backtrack, and if it works
    ;; we carry on with the other goals.
    [(builtin? (car goals))
     (let ([s2 (run-builtin (car goals) s)])
       (cond [(not s2) (fk)]
             [else (solve (cdr goals) s2 sk fk)]))]
    ;; Otherwise work on the first goal and save the rest for later.
    [else
     (let* ([first-goal (car goals)]
            [other-goals (cdr goals)]
            [candidates (lookup first-goal)])
       (try-clauses candidates first-goal other-goals s sk fk))]))

;; Try the candidate clauses for `goal` one at a time.
(define (try-clauses clauses goal other-goals s sk fk)
  (cond
    ;; Nothing left to try: this path failed, so backtrack.
    [(null? clauses) (fk)]
    [else
     (let* ([renamed (rename-clause (car clauses))]
            [new-head (car renamed)]
            [new-body (cdr renamed)]
            ;; Does our goal match this clause's head?
            [s2 (unify goal new-head s)]
            ;; This is the BACKTRACK POINT: "try the next clause".
            ;; It starts again from the ORIGINAL s, so anything
            ;; filled in while trying this clause is forgotten.
            [try-next (λ ()
                        (try-clauses (cdr clauses) goal other-goals
                                     s sk fk))])
       (cond
         ;; No match: go straight to the next clause.
         [(not s2) (try-next)]
         ;; Match! Prove the clause's body, then the other goals.
         ;; If that ever fails, we fall back to try-next.
         [else (solve (append new-body other-goals) s2 sk try-next)]))]))

;; ------------------------------------------------------------
;; PART 7: ASKING QUESTIONS
;; ------------------------------------------------------------

;; Find ALL the answers to a goal. Each answer is the goal with its
;; blanks filled in.
(define (query goal)
  ;; Turn the ?symbols in the question into real blanks.
  (define g (rename-term goal (make-hasheq)))
  (define results '())

  ;; On each solution: save it, then call fk to force a backtrack
  ;; so we go looking for the next one.
  (define (on-success s fk)
    (set! results (cons (deep-walk g s) results))
    (fk))

  ;; When there are no more choices, hand back what we collected.
  ;; (We added to the front, so flip it to get the order found.)
  (define (on-failure)
    (reverse results))

  (solve (list g) (hash) on-success on-failure))

;; Find just the FIRST answer, or #f if there isn't one.
(define (query-first goal)
  (define g (rename-term goal (make-hasheq)))

  ;; On the first solution, just return it. We never call fk,
  ;; so the search stops right here.
  (define (on-success s fk)
    (deep-walk g s))

  (define (on-failure)
    #f)

  (solve (list g) (hash) on-success on-failure))

;; ------------------------------------------------------------
;; TESTS
;; Run with:  raco test engine.rkt
;; ------------------------------------------------------------

(module+ test
  (require rackunit)

  ;; ---------- new-var ----------

  (let ([v (new-var '?x)])
    ;; It makes a var struct...
    (check-true (var? v))
    ;; ...and remembers the name we gave it.
    (check-equal? (var-name v) '?x))

  ;; Each call increases the counter by one, so ids are consecutive.
  (let* ([a (new-var '?x)]
         [b (new-var '?x)])
    (check-equal? (var-id b) (add1 (var-id a))))

  ;; Two vars with the SAME name are still different vars.
  (let ([a (new-var '?x)]
        [b (new-var '?x)])
    (check-not-equal? a b)
    (check-false (eq? a b)))

  ;; ---------- is-var-symbol? ----------

  ;; Symbols starting with ? are variables.
  (check-true (is-var-symbol? '?x))
  (check-true (is-var-symbol? '?who))
  (check-true (is-var-symbol? '?))

  ;; Other symbols are not.
  (check-false (is-var-symbol? 'x))
  (check-false (is-var-symbol? 'append))
  (check-false (is-var-symbol? 'mel?))

  ;; Things that aren't symbols are not.
  (check-false (is-var-symbol? 5))
  (check-false (is-var-symbol? "?x"))
  (check-false (is-var-symbol? '(?x)))
  (check-false (is-var-symbol? '()))

  ;; ---------- rename-term ----------

  ;; Things that aren't variables come back unchanged.
  (check-equal? (rename-term 5 (make-hasheq)) 5)
  (check-equal? (rename-term 'melanie (make-hasheq)) 'melanie)
  (check-equal? (rename-term '() (make-hasheq)) '())
  (check-equal? (rename-term '(f a 1) (make-hasheq)) '(f a 1))

  ;; A ?symbol becomes a real var that keeps its name.
  (let ([r (rename-term '?x (make-hasheq))])
    (check-true (var? r))
    (check-equal? (var-name r) '?x))

  ;; Inside a list, the plain parts stay and the ?parts become vars.
  (let ([r (rename-term '(f ?x a) (make-hasheq))])
    (check-equal? (first r) 'f)
    (check-true (var? (second r)))
    (check-equal? (third r) 'a))

  ;; Same name twice in one copy => the SAME var (eq? = same object).
  (let ([r (rename-term '(f ?x ?x) (make-hasheq))])
    (check-eq? (second r) (third r)))

  ;; Different names => different vars.
  (let ([r (rename-term '(f ?x ?y) (make-hasheq))])
    (check-not-eq? (second r) (third r)))

  ;; Dotted patterns work: the two ?h's in the append rule match up.
  (let* ([r (rename-term '(append (?h . ?t) ?y (?h . ?z)) (make-hasheq))]
         [first-list (second r)]     ; (?h . ?t)
         [last-list  (fourth r)])    ; (?h . ?z)
    (check-true (var? (car first-list)))
    (check-true (var? (cdr first-list)))
    (check-eq? (car first-list) (car last-list))       ; same ?h
    (check-not-eq? (cdr first-list) (cdr last-list)))  ; ?t and ?z differ

  ;; The table records each name once.
  (let ([env (make-hasheq)])
    (rename-term '(f ?x ?x ?y) env)
    (check-equal? (hash-count env) 2)
    (check-true (hash-has-key? env '?x))
    (check-true (hash-has-key? env '?y)))

  ;; A NEW table gives NEW vars (this is "each use of a rule is fresh").
  (let ([r1 (rename-term '?x (make-hasheq))]
        [r2 (rename-term '?x (make-hasheq))])
    (check-not-eq? r1 r2))

  ;; The SAME table reused gives the same var.
  (let* ([env (make-hasheq)]
         [r1 (rename-term '?x env)]
         [r2 (rename-term '?x env)])
    (check-eq? r1 r2))

  ;; ---------- walk ----------

  (let ([x (new-var '?x)]
        [a (new-var '?a)]
        [b (new-var '?b)])
    ;; Not a blank: comes back unchanged.
    (check-equal? (walk 5 (hash)) 5)
    ;; An empty blank walks to itself.
    (check-equal? (walk x (hash)) x)
    ;; A filled-in blank walks to its value.
    (check-equal? (walk x (hash x 5)) 5)
    ;; Chains are followed: a -> b -> 5.
    (check-equal? (walk a (hash a b b 5)) 5))

  ;; ---------- deep-walk ----------

  (let ([x (new-var '?x)]
        [y (new-var '?y)])
    ;; Blanks nested inside lists get replaced too.
    (check-equal? (deep-walk (list 'f x (list 'g y)) (hash x 1 y 2))
                  '(f 1 (g 2)))
    ;; Empty blanks are left as they are.
    (check-equal? (deep-walk (list 'f x) (hash))
                  (list 'f x)))

  ;; ---------- unify ----------

  (let ([x (new-var '?x)]
        [y (new-var '?y)])
    ;; Equal things unify without learning anything new.
    (check-equal? (unify 1 1 (hash)) (hash))
    ;; Different things don't.
    (check-false (unify 1 2 (hash)))

    ;; A blank unifies with a value, in either order.
    (check-equal? (walk x (unify x 5 (hash))) 5)
    (check-equal? (walk x (unify 5 x (hash))) 5)

    ;; Two blanks unify; filling in one fills in the other.
    (let ([s (unify x y (hash))])
      (check-not-false s)
      (check-equal? (walk x (unify y 3 s)) 3))

    ;; Blanks inside lists get filled in.
    (let ([s (unify (list 'f x y) (list 'f 1 2) (hash))])
      (check-equal? (walk x s) 1)
      (check-equal? (walk y s) 2))

    ;; Different names, or different lengths, fail.
    (check-false (unify (list 'f x) (list 'g 1) (hash)))
    (check-false (unify (list 'f x) (list 'f 1 2) (hash)))

    ;; The same blank can't be two different things.
    (check-false (unify (list 'f x x) (list 'f 1 2) (hash)))
    (check-not-false (unify (list 'f x x) (list 'f 1 1) (hash))))

  ;; ---------- occurs check ----------

  (let ([x (new-var '?x)])
    ;; ?x = (f ?x) is accepted when the check is off (the default)...
    (check-not-false (unify x (list 'f x) (hash)))
    ;; ...and rejected when it is on.
    (check-false (parameterize ([occurs-check? #t])
                   (unify x (list 'f x) (hash))))
    ;; Ordinary unification still works with the check on.
    (check-not-false (parameterize ([occurs-check? #t])
                       (unify x 5 (hash)))))

  ;; ---------- database: <- and lookup ----------

  (clear-db!)
  (<- (parent tom bob))
  (<- (parent tom liz))
  (<- (color red))
  (check-equal? (length db) 3)
  ;; lookup finds only clauses with the same predicate name...
  (check-equal? (length (lookup '(parent ?a ?b))) 2)
  (check-equal? (length (lookup '(color ?c))) 1)
  ;; ...and nothing for a predicate that doesn't exist.
  (check-equal? (length (lookup '(shape ?s))) 0)
  ;; Same name but a different number of items doesn't match.
  (check-equal? (length (lookup '(parent ?a))) 0)

  ;; ---------- rename-clause ----------

  (let* ([c (clause '(foo ?x ?x) '((bar ?x ?y)))]
         [renamed (rename-clause c)]
         [new-head (car renamed)]
         [new-body (cdr renamed)])
    ;; The ?x in the head and the ?x in the body are the SAME var.
    (check-eq? (second new-head) (second (first new-body)))
    ;; ?x and ?y are different vars.
    (check-not-eq? (second new-head) (third (first new-body))))

  ;; ---------- query: a family tree ----------

  (clear-db!)
  (<- (parent tom bob))
  (<- (parent tom liz))
  (<- (parent bob ann))
  (<- (grandparent ?x ?z) (parent ?x ?y) (parent ?y ?z))

  ;; A question with one blank gives every answer, in order.
  (check-equal? (query '(parent tom ?who))
                '((parent tom bob) (parent tom liz)))
  ;; A true fact with no blanks gives one answer.
  (check-equal? (query '(parent bob ann))
                '((parent bob ann)))
  ;; A false fact gives no answers.
  (check-equal? (query '(parent ann tom)) '())
  ;; Rules work: grandparent uses parent twice.
  (check-equal? (query '(grandparent tom ?who))
                '((grandparent tom ann)))
  ;; We can ask "backwards" too: who are Ann's grandparents?
  (check-equal? (query '(grandparent ?who ann))
                '((grandparent tom ann)))

  ;; ---------- query-first ----------

  (check-equal? (query-first '(parent tom ?who)) '(parent tom bob))
  (check-equal? (query-first '(parent ann tom)) #f)

  ;; ---------- query: append ----------

  (clear-db!)
  (<- (append () ?x ?x))
  (<- (append (?h . ?t) ?y (?h . ?z))
      (append ?t ?y ?z))

  ;; Forwards: join (1 2) and (3).
  (check-equal? (query '(append (1 2) (3) ?z))
                '((append (1 2) (3) (1 2 3))))
  ;; Joining with the empty list changes nothing.
  (check-equal? (query '(append () (1 2) ?z))
                '((append () (1 2) (1 2))))
  ;; Backwards: all the ways to split (1 2) into two lists.
  (check-equal? (query '(append ?x ?y (1 2)))
                '((append () (1 2) (1 2))
                  (append (1) (2) (1 2))
                  (append (1 2) () (1 2))))
  ;; Checking a true statement and a false one.
  (check-equal? (length (query '(append (1) (2) (1 2)))) 1)
  (check-equal? (query '(append (1) (2) (2 1))) '())

  ;; ---------- query: member ----------

  (clear-db!)
  (<- (member ?x (?x . ?rest)))
  (<- (member ?x (?y . ?rest))
      (member ?x ?rest))

  ;; Each element of the list is an answer, in order.
  (check-equal? (query '(member ?e (1 2 3)))
                '((member 1 (1 2 3))
                  (member 2 (1 2 3))
                  (member 3 (1 2 3))))
  ;; Checking membership directly.
  (check-equal? (length (query '(member 2 (1 2 3)))) 1)
  (check-equal? (query '(member 9 (1 2 3))) '())

  ;; ---------- eval-arith ----------

  (check-equal? (eval-arith 5 (hash)) 5)
  (check-equal? (eval-arith '(+ 1 2) (hash)) 3)
  (check-equal? (eval-arith '(* (+ 1 2) (- 10 4)) (hash)) 18)

  (let ([x (new-var '?x)])
    ;; Filled-in blanks are looked up.
    (check-equal? (eval-arith (list '+ x 1) (hash x 4)) 5)
    ;; An empty blank is an error: we can't do math with it.
    (check-exn exn:fail? (lambda () (eval-arith (list '+ x 1) (hash)))))

  ;; ---------- built-ins inside queries ----------

  (clear-db!)

  ;; `is` fills in a blank with the result of the math.
  (check-equal? (query '(is ?x (+ 1 2))) '((is 3 (+ 1 2))))
  ;; Comparisons succeed (one answer) or fail (no answers).
  (check-equal? (query '(< 1 2)) '((< 1 2)))
  (check-equal? (query '(< 2 1)) '())
  (check-equal? (query '(>= 2 2)) '((>= 2 2)))
  (check-equal? (query '(=/= 1 2)) '((=/= 1 2)))
  (check-equal? (query '(=/= 2 2)) '())
  (check-equal? (query '(=:= (+ 1 1) 2)) '((=:= (+ 1 1) 2)))

  ;; A rule that uses arithmetic: factorial.
  (<- (fact 0 1))
  (<- (fact ?n ?f)
      (> ?n 0)
      (is ?m (- ?n 1))
      (fact ?m ?g)
      (is ?f (* ?n ?g)))
  (check-equal? (query '(fact 0 ?f)) '((fact 0 1)))
  (check-equal? (query '(fact 5 ?f)) '((fact 5 120)))

  ;; ---------- 8 queens ----------

  ;; The board is a list of row numbers, one for each column.
  ;; (4 2 7 3 6 8 5 1) means: one queen in row 4, the next in row 2...
  ;; (Our solution builds the list from the LAST column back to the
  ;; first, so each list is in reverse column order.)

  (clear-db!)

  ;; range(Lo, Hi, List): List is Lo, Lo+1, ..., Hi
  (<- (range ?n ?n (?n)))
  (<- (range ?lo ?hi (?lo . ?rest))
      (< ?lo ?hi)
      (is ?next (+ ?lo 1))
      (range ?next ?hi ?rest))

  ;; select(X, List, Rest): X is one item of List, and Rest is the
  ;; list with that one item taken out.
  (<- (select ?x (?x . ?rest) ?rest))
  (<- (select ?x (?y . ?ys) (?y . ?zs))
      (select ?x ?ys ?zs))

  ;; no-attack(Q, Placed, D): a queen in row Q is safe from every
  ;; queen in Placed. D is how many columns away the first queen
  ;; in Placed is, so the diagonals through it are rows Y+D and Y-D.
  (<- (no-attack ?q () ?d))
  (<- (no-attack ?q (?y . ?ys) ?d)
      (is ?up (+ ?y ?d))
      (=/= ?q ?up)
      (is ?down (- ?y ?d))
      (=/= ?q ?down)
      (is ?d2 (+ ?d 1))
      (no-attack ?q ?ys ?d2))

  ;; place(Unplaced, Placed, Result): put each of the Unplaced rows
  ;; into its own column, one at a time, never creating an attack.
  (<- (place () ?qs ?qs))
  (<- (place ?unplaced ?placed ?qs)
      (select ?q ?unplaced ?rest)
      (no-attack ?q ?placed 1)
      (place ?rest (?q . ?placed) ?qs))

  ;; queens(N, Qs): Qs is a way to put N queens on an N x N board.
  (<- (queens ?n ?qs)
      (range 1 ?n ?ns)
      (place ?ns () ?qs))

  ;; First, check the small pieces on their own.
  (check-equal? (query '(range 1 4 ?l)) '((range 1 4 (1 2 3 4))))
  (check-equal? (length (query '(select ?x (1 2 3) ?rest))) 3)
  (check-equal? (length (query '(no-attack 3 (1) 1))) 1)   ; row 3 is safe from row 1
  (check-equal? (length (query '(no-attack 2 (1) 1))) 0)   ; same diagonal

  ;; The famous counts: how many ways to place N queens.
  (check-equal? (length (query '(queens 1 ?qs))) 1)
  (check-equal? (length (query '(queens 2 ?qs))) 0)
  (check-equal? (length (query '(queens 3 ?qs))) 0)
  (check-equal? (length (query '(queens 4 ?qs))) 2)
  (check-equal? (length (query '(queens 5 ?qs))) 10)
  (check-equal? (length (query '(queens 6 ?qs))) 4)

  ;; For 4 queens there are exactly two boards, and we can list them.
  (check-equal? (query '(queens 4 ?qs))
                '((queens 4 (3 1 4 2))
                  (queens 4 (2 4 1 3))))

  ;; Don't just trust the counts: check the boards with plain Racket
  ;; code that has nothing to do with our Prolog engine.
  ;; A board is valid when all the rows are different and no two
  ;; queens are on the same diagonal (their row difference would
  ;; equal their column difference).
  (define (valid-queens? qs)
    (let ([n (length qs)])
      (and (equal? (sort qs <) (range 1 (add1 n)))
           (for*/and ([i (in-range n)]
                      [j (in-range (add1 i) n)])
             (not (= (abs (- (list-ref qs i) (list-ref qs j)))
                     (- j i)))))))

  ;; Our checker should itself be trustworthy: try known boards.
  (check-true (valid-queens? '(2 4 1 3)))
  (check-false (valid-queens? '(1 2 3 4)))    ; all on one diagonal
  (check-false (valid-queens? '(1 1 3 4)))    ; two in the same row

  ;; The real test: all of 8 queens.
  ;; This one may take a few seconds to run.
  (let ([answers (query '(queens 8 ?qs))])
    ;; There are 92 solutions to 8 queens.
    (check-equal? (length answers) 92)
    ;; All 92 are different from each other.
    (check-equal? (length (remove-duplicates answers)) 92)
    ;; And every one is a valid board.
    ;; Each answer looks like (queens 8 (4 2 7 ...)), so the board
    ;; is its third item.
    (for ([a answers])
      (check-true (valid-queens? (third a)))))

  ;; Finding just one solution is much quicker.
  (check-true (valid-queens? (third (query-first '(queens 8 ?qs))))))