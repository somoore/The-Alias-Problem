; Two histories of a read under the same user, resource and timestamp.
; Each has a slot in a pair of distinct agents from {1,2,3}.
; Slot false denotes the first entry. A retained report lists agents 1 and 2.
(set-logic QF_LIA)
(declare-const u Int)
(declare-const v Int)
(declare-const s Bool)
(declare-const a Int)
(declare-const b Int)
(declare-const t Bool)
(define-fun firstCaller () Int (ite s v u))
(define-fun secondCaller () Int (ite t b a))
(define-fun roster ((i Int) (j Int)) Bool
  (and (<= 1 i) (<= i 3) (<= 1 j) (<= j 3) (distinct i j)))
(define-fun fitsReport ((x Int)) Bool (or (= x 1) (= x 2)))
(assert (and (roster u v) (roster a b)))
(assert (and (fitsReport firstCaller) (fitsReport secondCaller)))
(assert (distinct firstCaller secondCaller))
(push 1)
; Shared roster, no slot recorded. Two callers still fit.
(assert (and (= u 1) (= v 2) (= a 1) (= b 2)))
(check-sat) ; sat
; A shared roster plus matching slot receipts rules out this conflict.
(assert (= s t))
(check-sat) ; unsat
(pop 1)
; Allow drift. Matching slots can again hide different callers.
(assert (= s t))
(check-sat) ; sat
; Can ANY one-bit code work for the three slot-zero inputs in the paper?
; These three inputs are pairwise confusable, each on a different report.
(reset)
(set-logic QF_UF)
(declare-const ash Bool)
(declare-const bea Bool)
(declare-const cy Bool)
(assert (distinct ash bea))
(assert (distinct bea cy))
(assert (distinct cy ash))
(check-sat) ; unsat
