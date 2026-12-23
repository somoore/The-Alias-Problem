import SweepCost

/-!
Recover both parts of the plan and a worst perturbation by sorting
indices. Distinct items keep their indices, even when all keys tie.
-/

namespace Sweep.Events
noncomputable section

variable {n : ℕ}

/-- A largest-first prefix. When the requested count exceeds n
the prefix contains every index. -/
def topIndices (f : Fin n → ℝ) (p : ℕ) : Finset (Fin n) :=
  ((Heap.sort (fun i => -f i) (List.finRange n)).1.take p).toFinset

theorem topIndices_spec (f : Fin n → ℝ) (p : ℕ) :
    (topIndices f p).card = min p n ∧
    ∀ i ∈ topIndices f p, ∀ j ∉ topIndices f p, f j ≤ f i := by
  let xs := (Heap.sort (fun i => -f i) (List.finRange n)).1
  obtain ⟨perm, sorted, _⟩ := Heap.sort_spec (fun i => -f i) (List.finRange n)
    (show (List.finRange n).length ≤ n from List.length_finRange.le)
  have nd : xs.Nodup := perm.nodup_iff.mpr (List.nodup_finRange n)
  have len : xs.length = n := perm.length_eq.trans List.length_finRange
  have ord : xs.Pairwise (fun i j => -f i ≤ -f j) := sorted
  rw [← List.take_append_drop p xs] at ord
  constructor
  · exact (List.toFinset_card_of_nodup (nd.sublist (List.take_sublist p xs))).trans
      (by rw [List.length_take, len])
  · intro i hi j hj
    have mem : j ∈ xs := perm.mem_iff.mpr (List.mem_finRange j)
    rw [← List.take_append_drop p xs] at mem
    have tail := (List.mem_append.mp mem).resolve_left (fun h => hj (List.mem_toFinset.mpr h))
    exact neg_le_neg_iff.mp
      ((List.pairwise_append.mp ord).2.2 i (List.mem_toFinset.mp hi) j tail)

def heaped_top (w : Fin n → Curve) (p : ℕ) (t : ℝ) :=
  topIndices (fun i => weight (w i) t) p

theorem heaped_top_spec (w : Fin n → Curve) (p : ℕ) (t : ℝ) (hp : p ≤ n) :
    (heaped_top w p t).card = p ∧ ranked w (heaped_top w p t) t := by
  obtain ⟨len, high⟩ := topIndices_spec (fun i => weight (w i) t) p
  exact ⟨len.trans (min_eq_left hp), high⟩

/-- Only uncertain selected items have positive exposure. A zero key
in the prefix adds no charge, so this also handles a budget above n. -/
def heaped_attack (c : Fin n → Costs) (m : Fin n → Bool) (s : Finset (Fin n))
    (a : ℕ) (i : Fin n) : ℝ :=
  if i ∈ topIndices (exposed c m s) a then exposed c m s i else 0

theorem heaped_attack_spec (c : Fin n → Costs) (m : Fin n → Bool)
    (s : Finset (Fin n)) (a : ℕ) :
    allowed c a (heaped_attack c m s a) ∧
    ∀ δ, allowed c a δ → cost c m s δ ≤ cost c m s (heaped_attack c m s a) := by
  let d := exposed c m s
  let h := topIndices d a
  have ⟨card, high⟩ := topIndices_spec d a
  have pos (i : Fin n) : 0 ≤ d i := by
    unfold d exposed
    split
    · exact (c i).nonneg
    · exact le_rfl
  constructor
  · constructor
    · intro i
      unfold heaped_attack
      split
      · exact ⟨pos i, by unfold exposed; split; exact le_rfl; exact (c i).nonneg⟩
      · exact ⟨le_rfl, (c i).nonneg⟩
    · apply le_trans _ (card.le.trans (min_le_left _ _))
      apply Finset.card_le_card
      intro i hi
      by_contra miss
      have inc := (Finset.mem_filter.mp hi).2
      simp [heaped_attack, d, miss] at inc
  intro δ ok
  let q := Finset.univ.filter fun i => 0 < δ i
  have size : q.card ≤ min a n := le_min ok.2 (by simpa using q.card_le_univ)
  obtain ⟨r, incl, count⟩ := Finset.exists_superset_card_eq size
    (show min a n ≤ Fintype.card (Fin n) by rw [Fintype.card_fin]; exact min_le_right _ _)
  let loss (i : Fin n) := if i ∈ s ∧ m i then δ i else 0
  have right : (∑ i ∈ s, if m i then heaped_attack c m s a i else 0) = h.sum d := by
    have eq : (∑ i ∈ s, if m i then heaped_attack c m s a i else 0) =
        ∑ i, heaped_attack c m s a i := by
      rw [← Finset.sum_subset (Finset.subset_univ s)
        (f := heaped_attack c m s a) (fun i _ hi => by simp [heaped_attack, exposed, hi])]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases y : m i <;> simp [heaped_attack, exposed, hi, y]
    exact eq.trans (Fintype.sum_ite_mem h d)
  have left : (∑ i ∈ s, if m i then δ i else 0) = q.sum loss := by
    have eq : q.sum loss = ∑ i, loss i := by
      apply Finset.sum_subset (Finset.subset_univ q)
      intro i _ hi
      have zero : δ i = 0 := le_antisymm
        (le_of_not_gt (fun inc => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc⟩)))
        (ok.1 i).1
      simp [zero]
    rw [eq, ← Finset.sum_subset (Finset.subset_univ s)
      (f := loss) (fun i _ hi => by simp [loss, hi])]
    exact Finset.sum_congr rfl (fun i hi => by simp only [loss, hi, true_and])
  unfold cost
  rw [left, right]
  apply add_le_add le_rfl
  calc
    _ ≤ q.sum d := by
      apply Finset.sum_le_sum
      intro i _
      unfold exposed
      split
      · exact (ok.1 i).2
      · exact le_rfl
    _ ≤ r.sum d := Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => pos i)
    _ ≤ h.sum d := top_sum d high (count.trans card.symm)

theorem heaped_optimal (c : Fin n → Costs) (a : ℕ)
    {s : Finset (Fin n)} {t value : ℝ} (opt : optimal c a s t value) :
    allowed c a (heaped_attack c (mode c t) s a) ∧
    cost c (mode c t) s (heaped_attack c (mode c t) s a) = value := by
  obtain ⟨ok, worst⟩ := heaped_attack_spec c (mode c t) s a
  obtain ⟨δ, feasible, hit⟩ := opt.2.1
  exact ⟨ok, le_antisymm (opt.1 _ ok) (hit.ge.trans (worst _ feasible))⟩

end
end Sweep.Events
