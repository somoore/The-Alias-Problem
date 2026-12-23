import Std

/- Reciprocal support charges. Clearing separate denominators for prices
   and gains gives a common positive product. Each list position denotes
   one occurrence, including when multiple items have identical data. -/
namespace Prefix

structure Item where
  charge : Nat
  gain : Nat

def price (xs : List Item) := (xs.map Item.charge).sum
def reward (xs : List Item) := (xs.map Item.gain).sum

/-- A sorted split, affordable on the left and maximal even at ties. -/
def valid (xs : List Item) (cap : Nat) (kept rest : List Item) : Prop :=
  (kept ++ rest).Perm xs ∧ (kept ++ rest).Pairwise (fun i j => i.gain ≥ j.gain) ∧
  price kept ≤ cap ∧ ∀ i ∈ rest, cap < price kept + i.charge

private theorem cheaper {i j : Item} {prod : Nat} (pos : 0 < prod)
    (hi : i.charge * i.gain = prod) (hj : j.charge * j.gain = prod)
    (ge : i.gain ≥ j.gain) : i.charge ≤ j.charge := by
  have hp : 0 < i.gain := by
    apply Decidable.byContradiction
    intro bad
    have hz : i.gain = 0 := by omega
    rw [hz, Nat.mul_zero] at hi
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [hi, ← hj]
  exact Nat.mul_le_mul_left _ ge

theorem split {prod : Nat} (pos : 0 < prod) (xs : List Item)
    (recip : ∀ i ∈ xs, i.charge * i.gain = prod)
    (sorted : xs.Pairwise (fun i j => i.gain ≥ j.gain)) (cap : Nat) :
    ∃ kept rest, xs = kept ++ rest ∧ price kept ≤ cap ∧
      ∀ i ∈ rest, cap < price kept + i.charge := by
  induction xs generalizing cap with
  | nil => exact ⟨[], [], rfl, Nat.zero_le _, by simp⟩
  | cons x xs ih =>
    obtain ⟨ge, tail⟩ := List.pairwise_cons.mp sorted
    have hx := recip x (by simp)
    have hh : ∀ i ∈ xs, i.charge * i.gain = prod := fun i h => recip i (by simp [h])
    by_cases fit : x.charge ≤ cap
    · obtain ⟨kept, rest, eq, budget, full⟩ := ih hh tail (cap - x.charge)
      refine ⟨x :: kept, rest, by simp [eq], ?_, ?_⟩
      · change x.charge + price kept ≤ cap
        omega
      · intro i hi
        change cap < x.charge + price kept + i.charge
        have := full i hi
        omega
    · refine ⟨[], x :: xs, rfl, Nat.zero_le _, ?_⟩
      intro i hi
      change cap < 0 + i.charge
      rcases List.mem_cons.mp hi with rfl | h
      · omega
      · have := cheaper pos hx (hh i h) (ge i h)
        omega

theorem certificate {xs : List Item} {prod : Nat} (pos : 0 < prod)
    (recip : ∀ i ∈ xs, i.charge * i.gain = prod) (cap : Nat) :
    ∃ kept rest, valid xs cap kept rest := by
  let le := fun i j : Item => decide (i.gain ≥ j.gain)
  have perm := List.mergeSort_perm xs le
  have sorted : (xs.mergeSort le).Pairwise (fun i j => i.gain ≥ j.gain) :=
    (List.pairwise_mergeSort (le := le) (by simp [le]; omega)
      (by simp [le]; omega) xs).imp (by simp [le])
  obtain ⟨kept, rest, eq, budget, full⟩ :=
    split pos _ (fun i h => recip i (perm.mem_iff.mp h)) sorted cap
  rw [eq] at perm sorted
  exact ⟨kept, rest, perm, sorted, budget, full⟩

/-- If a competitor skips the first item, replace its first choice by that
    item. It costs no more and earns at least as much. -/
private theorem compareSorted {prod : Nat} (pos : 0 < prod) (kept rest : List Item)
    (recip : ∀ i ∈ kept ++ rest, i.charge * i.gain = prod)
    (sorted : (kept ++ rest).Pairwise (fun i j => i.gain ≥ j.gain))
    (cap : Nat) (budget : price kept ≤ cap)
    (full : ∀ i ∈ rest, cap < price kept + i.charge)
    (ys : List Item) (sub : ys.Sublist (kept ++ rest)) (fit : price ys ≤ cap) :
    reward ys ≤ reward kept := by
  induction kept generalizing cap ys with
  | nil =>
    cases ys with
    | nil => exact Nat.le_refl _
    | cons y ys =>
      have hy : y ∈ rest := sub.subset (by simp)
      have h := full y hy
      change cap < 0 + y.charge at h
      change y.charge + price ys ≤ cap at fit
      omega
  | cons x kept ih =>
    rw [List.cons_append] at recip sorted sub
    obtain ⟨ge, tail⟩ := List.pairwise_cons.mp sorted
    have hx := recip x (by simp)
    have hh : ∀ i ∈ kept ++ rest, i.charge * i.gain = prod :=
      fun i h => recip i (List.mem_cons_of_mem _ h)
    change x.charge + price kept ≤ cap at budget
    have step := ih hh tail (cap - x.charge) (by omega) (by
      intro i hi
      have h := full i hi
      change cap < x.charge + price kept + i.charge at h
      omega)
    cases sub with
    | cons _ h =>
      cases ys with
      | nil => exact Nat.zero_le _
      | cons y ys =>
        have hy := h.subset (show y ∈ y :: ys by simp)
        have gain := ge y hy
        have cheap := cheaper pos hx (hh y hy) gain
        change y.charge + price ys ≤ cap at fit
        have := step ys ((List.Sublist.cons y (List.Sublist.refl ys)).trans h) (by omega)
        change y.gain + reward ys ≤ x.gain + reward kept
        omega
    | cons_cons _ h =>
      rename_i ys
      change x.charge + price ys ≤ cap at fit
      exact Nat.add_le_add_left (step ys h (by omega)) _

theorem best {xs kept rest : List Item} {prod cap : Nat} (pos : 0 < prod)
    (recip : ∀ i ∈ xs, i.charge * i.gain = prod) (ok : valid xs cap kept rest)
    (ys : List Item) (sub : ys.Sublist xs) (fit : price ys ≤ cap) :
    reward ys ≤ reward kept := by
  obtain ⟨perm, sorted, budget, full⟩ := ok
  obtain ⟨zs, eq, h⟩ := List.exists_perm_sublist sub perm.symm
  unfold price at fit
  unfold reward
  rw [← (eq.map Item.charge).sum_nat] at fit
  rw [← (eq.map Item.gain).sum_nat]
  exact compareSorted pos kept rest (fun i hi => recip i (perm.mem_iff.mp hi))
    sorted cap budget full zs h fit

theorem certificate_iff {xs : List Item} {prod : Nat} (pos : 0 < prod)
    (recip : ∀ i ∈ xs, i.charge * i.gain = prod) (cap base threshold : Nat) :
    (∀ ys : List Item, ys.Sublist xs → price ys ≤ cap → base + reward ys ≤ threshold) ↔
    ∃ kept rest, valid xs cap kept rest ∧ base + reward kept ≤ threshold := by
  constructor
  · intro bound
    obtain ⟨kept, rest, ok⟩ := certificate pos recip cap
    obtain ⟨zs, eq, h⟩ := List.exists_perm_sublist (List.sublist_append_left kept rest) ok.1
    refine ⟨kept, rest, ok, ?_⟩
    have fit : price zs ≤ cap := by
      unfold price
      rw [(eq.map Item.charge).sum_nat]
      exact ok.2.2.1
    have result := bound zs h fit
    unfold reward at result
    rw [(eq.map Item.gain).sum_nat] at result
    exact result
  · rintro ⟨kept, rest, ok, bound⟩ ys sub fit
    exact Nat.le_trans (Nat.add_le_add_left (best pos recip ok ys sub fit) base) bound

end Prefix
