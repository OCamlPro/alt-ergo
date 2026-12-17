; The simplex finds `x = y = 10` as a minimum for the objective,
; but that is forbidden by `(distinct (* x y) 100)`.
; This tests ensures that the objective is backtracked properly in this case.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (<= 0 x 10))
(assert (<= 0 y 10))
(assert (distinct (* x y) 100))
(maximize (+ x y))
(check-sat)
(get-objectives)
