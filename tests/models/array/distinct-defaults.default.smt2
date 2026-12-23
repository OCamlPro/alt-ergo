; Arrays with the same known values that must be different get different
; default values.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun f ((Array Int Int)) Int)
(declare-const a (Array Int Int))
(declare-const c (Array Int Int))
(assert (= (select a 0) 1))
(assert (= (select c 0) 1))
(assert (distinct (f a) (f c)))
(check-sat)
(get-model)
