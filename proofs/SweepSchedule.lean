import SweepRefresh
import SweepCost

/-!
Tag each start and stop, sort once, and group consecutive equal times.
A constant curve can add a time to the mathematical schedule. Its batch
contains no update for that curve. Negative stops are folded into zero.
-/

namespace Sweep.Events
noncomputable section
open scoped Classical

variable {n : ℕ} {w : Fin n → Curve} {l u : ℝ} {ids : List (Fin n)}
variable {xs : List (Entry n)}

def tags (w : Fin n → Curve) : List (Entry n) :=
  (List.finRange n).map (fun i => (max 0 (start (w i)),i)) ++
  (List.finRange n).map (fun i => (max 0 (stop (w i)),i))

private def addTag (w : Fin n → Curve) (i : Fin n) (is : List (Fin n)) :=
  if start (w i) < stop (w i) then i :: is else is

private def pack (w : Fin n → Curve) (l : ℝ) (ids : List (Fin n)) :
    List (Entry n) → List (ℝ × List (Fin n))
  | [] => [(l,ids)]
  | (t,i) :: tail =>
    if t = l then pack w l (addTag w i ids) tail
    else (l,ids) :: pack w t (addTag w i []) tail

def agenda (w : Fin n → Curve) := pack w 0 [] (Heap.sort Prod.fst (tags w)).1

theorem tags_length (w : Fin n → Curve) : (tags w).length = 2*n := by
  simp [tags, two_mul]

theorem tags_sorted (w : Fin n → Curve) :
    let r := Heap.sort Prod.fst (tags w)
    r.1.Perm (tags w) ∧ r.1.Pairwise (fun x y => x.1 ≤ y.1) ∧
    r.2 ≤ 2 * (2*n) * (2 * Nat.log 2 (2*n+1) + 1) := by
  have h := Heap.sort_spec Prod.fst (tags w) (tags_length w).le
  rw [tags_length] at h
  exact h

private theorem times_mem :
    u ∈ (pack w l ids xs).map Prod.fst ↔ u = l ∨ ∃ i, (u,i) ∈ xs := by
  induction xs generalizing l ids with
  | nil => simp [pack]
  | cons head tail ih =>
    obtain ⟨t,i⟩ := head
    rw [pack]
    split
    · subst t
      rw [ih]
      simp only [List.mem_cons, Prod.mk.injEq]
      grind
    · simp only [List.map_cons, List.mem_cons, ih, Prod.mk.injEq]
      grind

private theorem times_sorted (sorted : xs.Pairwise (fun x y => x.1 ≤ y.1))
    (low : ∀ e ∈ xs, l ≤ e.1) :
    ((pack w l ids xs).map Prod.fst).Pairwise (· < ·) := by
  induction xs generalizing l ids with
  | nil => simp [pack]
  | cons head tail ih =>
    obtain ⟨t,i⟩ := head
    obtain ⟨bound,ord⟩ := List.pairwise_cons.mp sorted
    rw [pack]
    split
    · subst t
      exact ih ord bound
    · rename_i ne
      have lt : l < t := lt_of_le_of_ne (low _ List.mem_cons_self) (Ne.symm ne)
      refine List.pairwise_cons.mpr ⟨?_,ih ord bound⟩
      intro a ha
      rcases times_mem.mp ha with rfl | ⟨j,hj⟩
      · exact lt
      · exact lt.trans_le (bound (a,j) hj)

private theorem times_spec :
    u ∈ (agenda w).map Prod.fst ↔ u ∈ 0 :: switches w := by
  rw [agenda, times_mem]
  have perm := (tags_sorted w).1
  have mem (i : Fin n) : (u,i) ∈ (Heap.sort Prod.fst (tags w)).1 ↔ (u,i) ∈ tags w := perm.mem_iff
  simp only [mem]
  simp only [tags, List.mem_append, List.mem_map, List.mem_finRange,
    true_and, Prod.mk.injEq, List.mem_cons, switches, Finset.mem_sort, Finset.mem_filter,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ]
  by_cases pos : 0 < u
  · have cut (a : ℝ) : max 0 a = u ↔ a = u := by grind
    simp only [cut, ne_of_gt pos, pos, and_true, false_or]
    grind
  · simp only [pos, and_false, or_false]
    grind

theorem agenda_schedule (w : Fin n → Curve) :
    (agenda w).map Prod.fst = 0 :: switches w := by
  obtain ⟨perm,ordered,_⟩ := tags_sorted w
  have sorted : ((agenda w).map Prod.fst).Pairwise (· < ·) := by
    apply times_sorted ordered
    intro e he
    have mem := perm.subset he
    simp only [tags, List.mem_append, List.mem_map] at mem
    rcases mem with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> exact le_max_left _ _
  have nd : (0 :: switches w).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp [switches], Finset.sort_nodup _ _⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (sorted.imp fun h => h.le) (schedule w).1
    ((List.perm_ext_iff_of_nodup sorted.nodup nd).mpr fun _ => times_spec)

private def atTime (w : Fin n → Curve) (u : ℝ) (e : Entry n) : Option (Fin n) :=
  if start (w e.2) < stop (w e.2) ∧ e.1 = u then some e.2 else none

private theorem pack_perm (ordered : xs.Pairwise (fun x y => x.1 ≤ y.1))
    (low : ∀ e ∈ xs, l ≤ e.1) {is : List (Fin n)} (h : (u,is) ∈ pack w l ids xs) :
    is.Perm ((if l = u then ids else []) ++ xs.filterMap (atTime w u)) := by
  induction xs generalizing l ids with
  | nil =>
    simp only [pack, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons head tail ih =>
    obtain ⟨t,i⟩ := head
    obtain ⟨bound,ord⟩ := List.pairwise_cons.mp ordered
    rw [pack] at h
    split at h
    · subst t
      have p := ih ord bound h
      by_cases time : l = u
      · by_cases proper : start (w i) < stop (w i)
        · simp only [time, addTag, proper, List.filterMap_cons,
            atTime, and_self, ↓reduceIte, List.cons_append] at p ⊢
          exact p.trans List.perm_middle.symm
        · simpa [addTag, proper, atTime, time] using p
      · simpa [time, atTime] using p
    · rename_i ne
      have lt : l < t := lt_of_le_of_ne (low _ List.mem_cons_self) (Ne.symm ne)
      rcases List.mem_cons.mp h with same | rest
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        have no : tail.filterMap (atTime w u) = [] := by
          apply List.filterMap_eq_nil_iff.mpr
          intro e he
          have gt : u < e.1 := lt.trans_le (bound _ he)
          simp [atTime, gt.ne']
        simp [atTime, ne, no]
      · have p := ih ord bound rest
        have diff : l ≠ u := by
          rcases times_mem.mp (List.mem_map.mpr ⟨(u,is), rest, rfl⟩) with a | ⟨j,hj⟩
          · exact (lt.trans_eq a.symm).ne
          · exact (lt.trans_le (bound (u,j) hj)).ne
        by_cases time : t = u
        · by_cases proper : start (w i) < stop (w i) <;>
            simpa [addTag, proper, time, diff, atTime] using p
        · simpa [diff, time, atTime] using p

private theorem select_tag (f : Fin n → ℝ) :
    ((List.finRange n).map (fun i => (max 0 (f i),i))).filterMap (atTime w u) =
    (List.finRange n).filter (fun i => decide
      (start (w i) < stop (w i) ∧ max 0 (f i) = u)) := by
  rw [List.filterMap_map, ← List.filterMap_eq_filter]
  congr 1
  funext i
  simp [atTime, Option.guard]

private theorem tags_perm (w : Fin n → Curve) (u : ℝ) :
    ((tags w).filterMap (atTime w u)).Perm (changes w u) := by
  rw [tags, List.filterMap_append, select_tag, select_tag]
  have startL (i : Fin n) : 0 ≤ start (w i) := sub_nonneg.mpr (le_max_right _ _)
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · intro i
    have := startL i
    simp
    grind
  · refine List.Nodup.append ((List.nodup_finRange _).filter _)
      ((List.nodup_finRange _).filter _) ?_
    apply List.disjoint_left.mpr
    intro i hs ht
    have := startL i
    simp only [List.mem_filter, decide_eq_true_eq] at hs ht
    grind

theorem agenda_perm (h : (l,ids) ∈ agenda w) :
    ids.Perm (changes w l) := by
  obtain ⟨perm, ordered, _⟩ := tags_sorted w
  have low : ∀ e ∈ (Heap.sort Prod.fst (tags w)).1, 0 ≤ e.1 := by
    intro e he
    have mem := perm.subset he
    simp only [tags, List.mem_append, List.mem_map] at mem
    rcases mem with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> exact le_max_left _ _
  have p := pack_perm ordered low (w := w) (ids := []) h
  simp only [ite_self, List.nil_append] at p
  exact p.trans ((perm.filterMap _).trans (tags_perm w l))

theorem agenda_cover (h : (l,ids) ∈ agenda w) : ∀ i ∈ changes w l, i ∈ ids :=
  fun _ hi => (agenda_perm h).symm.subset hi

theorem agenda_size (w : Fin n → Curve) :
    ((agenda w).map fun b => b.2.length).sum ≤ 2*n := by
  have bound := changes_bound w
  rw [← agenda_schedule, List.map_map] at bound
  refine le_trans (le_of_eq (congrArg List.sum ?_)) bound
  apply List.map_eq_map_iff.mpr
  rintro ⟨u,is⟩ h
  exact (agenda_perm h).length_eq

end
end Sweep.Events

