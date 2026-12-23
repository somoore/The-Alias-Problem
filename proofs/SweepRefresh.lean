import SweepQueue

/-!
At the left endpoint, batch the slope changes by time. The queues keep
their old entries. Only curves changing slope require a fresh key.
-/

namespace Sweep.Events
noncomputable section
open scoped Classical

variable {n : ℕ} {w : Fin n → Curve} {s : Finset (Fin n)}
variable {l t : ℝ} {q : Queues n} {indices : List (Fin n)}

/-- The indices in a batch. Constant curves need no updates. -/
def changes (w : Fin n → Curve) (l : ℝ) : List (Fin n) :=
  (Finset.univ.filter fun i => start (w i) < stop (w i) ∧
    (start (w i) = l ∨ stop (w i) = l)).toList

theorem change_iff (i : Fin n) (lt : l < t) (cell : clear (w i) l t) :
    i ∈ changes w l ↔ ¬(rising (w i) l ↔ rising (w i) t) := by
  simp only [changes, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, rising]
  unfold clear at cell
  grind

private def enqueue (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ)
    (q : Queues n) (i : Fin n) : Queues n :=
  if i ∈ s ∧ ¬ rising (w i) t then
    ⟨(Heap.push Prod.fst (weight (w i) t,i) q.flat).1,q.rise⟩
  else if i ∉ s ∧ rising (w i) t then
    ⟨q.flat,(Heap.push Prod.fst (-(w i).g,i) q.rise).1⟩
  else q

/-- Process a supplied batch in one pass. -/
def refresh (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ)
    (q : Queues n) (indices : List (Fin n)) : Queues n :=
  indices.foldl (enqueue w s t) q

/-- Every missing entry belongs to an item in the pending batch. -/
private structure Pending (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ)
    (q : Queues n) (ids : List (Fin n)) : Prop where
  flatOK : Heap.Valid Prod.fst q.flat
  riseOK : Heap.Valid Prod.fst q.rise
  flats : ∀ e, flatAt w s t e → e ∈ q.flat.items ∨ e.2 ∈ ids
  rises : ∀ e, riseAt w s t e → e ∈ q.rise.items ∨ e.2 ∈ ids

private theorem enqueue_spec {i : Fin n} (p : Pending w s t q (i :: indices)) :
    Pending w s t (enqueue w s t q i) indices ∧
    (enqueue w s t q i).size ≤ q.size + 1 := by
  unfold enqueue
  split
  · rename_i flag
    obtain ⟨good, eq⟩ := Heap.push_spec (weight (w i) t,i) p.flatOK
    refine ⟨⟨good, p.riseOK, ?_, ?_⟩, ?_⟩
    · intro e he
      have prev := p.flats e he
      simp only [eq, Multiset.mem_add, Multiset.mem_singleton]
      rcases prev with old | rest
      · exact Or.inl (Or.inr old)
      rcases List.mem_cons.mp rest with first | tail
      · exact Or.inl (Or.inl (Prod.ext (by rw [he.2.2, first]) first))
      · exact Or.inr tail
    · intro e he
      refine (p.rises e he).imp_right fun rest => (List.mem_cons.mp rest).resolve_left ?_
      intro ei
      exact he.1 (ei.symm ▸ flag.1)
    · simp only [Queues.size, eq, Multiset.card_add, Multiset.card_singleton]
      omega
  · rename_i notflat
    split
    · rename_i flag
      obtain ⟨good, eq⟩ := Heap.push_spec (-(w i).g,i) p.riseOK
      refine ⟨⟨p.flatOK, good, ?_, ?_⟩, ?_⟩
      · intro e he
        refine (p.flats e he).imp_right fun rest => (List.mem_cons.mp rest).resolve_left ?_
        intro ei
        exact flag.1 (ei ▸ he.1)
      · intro e he
        have prev := p.rises e he
        simp only [eq, Multiset.mem_add, Multiset.mem_singleton]
        rcases prev with old | rest
        · exact Or.inl (Or.inr old)
        rcases List.mem_cons.mp rest with first | tail
        · exact Or.inl (Or.inl (Prod.ext (by rw [he.2.2, first]) first))
        · exact Or.inr tail
      · simp only [Queues.size, eq, Multiset.card_add, Multiset.card_singleton]
        omega
    · rename_i notrise
      refine ⟨⟨p.flatOK,p.riseOK,?_,?_⟩, Nat.le_succ _⟩
      · intro e he
        refine (p.flats e he).imp_right fun rest => (List.mem_cons.mp rest).resolve_left ?_
        rintro rfl
        exact notflat ⟨he.1,he.2.1⟩
      · intro e he
        refine (p.rises e he).imp_right fun rest => (List.mem_cons.mp rest).resolve_left ?_
        rintro rfl
        exact notrise ⟨he.1,he.2.1⟩

private theorem fill (p : Pending w s t q indices) :
    Represents w s t (refresh w s t q indices) ∧
      (refresh w s t q indices).size ≤ q.size + indices.length := by
  induction indices generalizing q with
  | nil =>
    exact ⟨⟨p.flatOK,p.riseOK,fun e h => (p.flats e h).resolve_right List.not_mem_nil,
      fun e h => (p.rises e h).resolve_right List.not_mem_nil⟩, le_rfl⟩
  | cons i is ih =>
    obtain ⟨ready, size⟩ := enqueue_spec p
    obtain ⟨done, bound⟩ := ih ready
    exact ⟨done, bound.trans (by rw [List.length_cons]; omega)⟩

def initial (w : Fin n → Curve) (s : Finset (Fin n)) : Queues n :=
  refresh w s 0 ⟨.empty,.empty⟩ (List.finRange n)

theorem initial_spec (w : Fin n → Curve) (s : Finset (Fin n)) :
    Represents w s 0 (initial w s) ∧ (initial w s).size ≤ n := by
  have p : Pending w s 0 ⟨.empty,.empty⟩ (List.finRange n) :=
    ⟨Heap.empty_valid, Heap.empty_valid,
      fun _ _ => Or.inr (by simp), fun _ _ => Or.inr (by simp)⟩
  obtain ⟨rep, len⟩ := fill p
  exact ⟨rep, len.trans (by simp [Queues.size, Heap.items])⟩

/-- Under an event-free open interval, the old queues retain the key of
    every item that stays eligible. A flat score does not change, and a
    rising score is stored by its time-independent intercept. -/
theorem refresh_spec (v : Represents w s l q) (lt : l < t)
    (cell : ∀ i, clear (w i) l t) (cover : ∀ i ∈ changes w l, i ∈ indices) :
    Represents w s t (refresh w s t q indices) ∧
    (refresh w s t q indices).size ≤ q.size + indices.length := by
  apply fill
  refine ⟨v.flatOK, v.riseOK, ?_, ?_⟩
  · intro e he
    by_cases h : e.2 ∈ changes w l
    · exact Or.inr (cover _ h)
    have same := not_not.mp (mt (change_iff _ lt (cell _)).mpr h)
    refine Or.inl (v.flats _ ⟨he.1, mt same.mp he.2.1, ?_⟩)
    simpa only [between (cell e.2) le_rfl lt.le, ite_eq_right he.2.1, add_zero] using he.2.2
  · intro e he
    by_cases h : e.2 ∈ changes w l
    · exact Or.inr (cover _ h)
    have same := not_not.mp (mt (change_iff _ lt (cell _)).mpr h)
    exact Or.inl (v.rises _ ⟨he.1, same.mpr he.2.1, he.2.2⟩)

theorem batches_bound (w : Fin n → Curve) {times : List ℝ} (nd : times.Nodup) :
    (times.map fun l => (changes w l).length).sum ≤ 2*n := by
  rw [← List.sum_toFinset _ nd]
  let hit (l : ℝ) (i : Fin n) :=
    start (w i) < stop (w i) ∧ (start (w i) = l ∨ stop (w i) = l)
  have length (l : ℝ) :
      (changes w l).length = ∑ i, if hit l i then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, changes, Finset.length_toList]
  simp_rw [length]
  rw [Finset.sum_comm]
  have two (i : Fin n) : (∑ l ∈ times.toFinset, if hit l i then (1 : ℕ) else 0) ≤ 2 := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine (Finset.card_le_card (t := {start (w i),stop (w i)}) ?_).trans Finset.card_le_two
    intro l hl
    obtain ⟨_, _, h⟩ := Finset.mem_filter.mp hl
    simpa only [Finset.mem_insert, Finset.mem_singleton, eq_comm] using h
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => two i)).trans
    (by simp [Nat.mul_comm])

/-- Zero is processed once. Each curve contributes at most one start and
    one stop across the whole schedule, even when many times coincide. -/
theorem changes_bound (w : Fin n → Curve) :
    ((0 :: switches w).map fun l => (changes w l).length).sum ≤ 2*n := by
  apply batches_bound
  unfold switches
  rw [List.nodup_cons]
  exact ⟨by simp, Finset.sort_nodup _ _⟩

end
end Sweep.Events

