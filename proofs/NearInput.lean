import Dyadic

namespace Near

open Anchor Selection

/-- Pad only nontrivial instances. The fixed examples for targets zero
    and above the total avoid imposing a promise on SUBSET SUM. -/
def prepare (vs : List Nat) (t : Nat) (h : 0 < t) (le : t ≤ vs.sum) : Input where
  values := (padded vs t h).values
  p := vs.length
  B := t + vs.length
  positive := (padded vs t h).positive
  count := by simp [padded, Nat.two_mul]
  hp := by cases vs <;> simp_all
  target := by omega
  bounded := by
    have s (xs : List Nat) : (xs.map Nat.succ).sum = xs.sum + xs.length := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
    simp only [padded, List.sum_append, s]
    omega

def source (vs : List Nat) (t : Nat) : Input :=
  if h : 0 < t then
    if le : t ≤ vs.sum then prepare vs t h le
    else prepare [2] 1 (by decide) (by decide)
  else prepare [2] 2 (by decide) (by decide)

def near (a : Data) (i : Row) : Prop :=
  i.fixed = (a.p + 1) * a.costDen ∧ 0 < i.nominal ∧
  (i.nominal - a.costDen + (a.costDen - i.nominal)) * 2 ^ a.rows.length < a.costDen ∧
  (i.hit.gain - a.p * a.costDen + (a.p * a.costDen - i.hit.gain)) * 2 ^ a.rows.length < a.costDen

def restriction (a : Data) : Prop :=
  a.costDen = 2 ^ (a.costDen - 1).size ∧ 0 < a.p ∧ 0 < a.limit ∧
  ∀ i ∈ a.rows, near a i

def test (a : Data) : Bool :=
  decide (a.costDen = 2 ^ (a.costDen - 1).size) && decide (0 < a.p) && decide (0 < a.limit) &&
  a.rows.all fun i =>
    decide (i.fixed = (a.p + 1) * a.costDen) && decide (0 < i.nominal) &&
    decide ((i.nominal - a.costDen + (a.costDen - i.nominal)) * 2 ^ a.rows.length < a.costDen) &&
    decide ((i.hit.gain - a.p * a.costDen + (a.p * a.costDen - i.hit.gain)) *
      2 ^ a.rows.length < a.costDen)

theorem test_iff (a : Data) : test a = true ↔ restriction a := by
  simp [test, restriction, near, and_assoc]

end Near
