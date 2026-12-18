(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-fun f ((Array Int Int)) Int)
(assert
  (not
    (= (f (store ((as ae.const (Array Int Int)) x) 0 y))
       (f ((as ae.const (Array Int Int)) z)))))
(assert (= y z))
(assert (= x z))
(check-sat)
