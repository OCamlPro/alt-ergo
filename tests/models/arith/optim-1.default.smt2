; The simplex finds `x = y = -10` as a minimum for the objective,
; but that is forbidden by `(distinct (* x y) 100)`.
; This tests ensures that the objective is backtracked properly in this case.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (<= (- 10) x 0))
(assert (<= (- 10) y 0))
(assert (distinct (* x y) 100))
(minimize (+ x y))
(check-sat)
(get-objectives)
