import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Indexed score curves for the unit-charge problem. The left slope at t is
used for repairs, including all ties at a switch. Every index is distinct,
even when its scores coincide with another item's.
-/
namespace Sweep.Events

structure Curve where
  s : ℝ
  f : ℝ
  g : ℝ

def weight (i : Curve) (t : ℝ) := max i.s (min i.f (i.g + t))
def start (i : Curve) := max i.s i.g - i.g
def stop (i : Curve) := i.f - i.g
def rising (i : Curve) (t : ℝ) := start i < t ∧ t ≤ stop i

/-- Both ends are allowed to be switch times. -/
def clear (i : Curve) (l t : ℝ) : Prop :=
  0 ≤ l ∧ (stop i ≤ start i ∨ ((start i ≤ l ∨ t ≤ start i) ∧ (stop i ≤ l ∨ t ≤ stop i)))

theorem clipped (i : Curve) (u : ℝ) :
    max i.s (i.f - max 0 (i.f - i.g - u)) = weight i u := by
  unfold weight
  grind

open scoped Classical

theorem between {i : Curve} {l u t : ℝ} (h : clear i l t) (left : l ≤ u) (right : u ≤ t) :
    weight i t = weight i u + if rising i t then t-u else 0 := by
  unfold clear rising start stop weight at *
  grind

variable {n : ℕ} (w : Fin n → Curve)

def ranked (s : Finset (Fin n)) (t : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∉ s, weight (w y) t ≤ weight (w x) t

def repairable (s : Finset (Fin n)) (t : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∉ s, weight (w y) t ≤ weight (w x) t ∨
    (¬ rising (w x) t ∧ rising (w y) t)

structure Swap (s : Finset (Fin n)) (t : ℝ) (x y : Fin n) : Prop where
  selected : x ∈ s
  rejected : y ∉ s
  flat : ¬ rising (w x) t
  rise : rising (w y) t
  crossed : weight (w x) t < weight (w y) t
  weakest : ∀ i ∈ s, ¬ rising (w i) t → weight (w x) t ≤ weight (w i) t
  strongest : ∀ i ∉ s, rising (w i) t → weight (w i) t ≤ weight (w y) t

variable {w} {s q v : Finset (Fin n)} {l t u : ℝ} {x y : Fin n}

/-- Only a rejected rise can overtake a selected flat. -/
theorem advance (old : ranked w s l) (lt : l ≤ t) (h : ∀ i, clear (w i) l t) :
    repairable w s t := by
  intro x hx y hy
  have prior := old x hx y hy
  rw [between (h y) le_rfl lt, between (h x) le_rfl lt]
  split_ifs <;> grind

theorem exchange (h : repairable w s t) (a : Swap w s t x y) :
    repairable w (insert y (s.erase x)) t := by
  intro i hi j hj
  have yi := a.rejected
  have xi := a.selected
  have cross := a.crossed
  simp only [Finset.mem_insert, Finset.mem_erase] at hi hj
  have low (z) (hz : z ∈ s) : weight (w x) t ≤ weight (w z) t := by
    rcases h z hz y yi with k | k
    · exact cross.le.trans k
    · exact a.weakest _ hz k.1
  have high (z) (hz : z ∉ s) : weight (w z) t ≤ weight (w y) t := by
    rcases h x xi z hz with k | k
    · exact k.trans cross.le
    · exact a.strongest _ hz k.2
  have out : j = x ∨ j ∉ s := by grind
  rcases hi with rfl | hi <;> rcases out with rfl | hj'
  · exact Or.inl cross.le
  · exact Or.inl (high _ hj')
  · exact Or.inl (low _ hi.2)
  · exact h _ hi.2 _ hj'

/-- Time advances only after the selected set is ranked. All strict swaps
    at a given time occur before the next advance. Record the entrants. -/
inductive Trace (w : Fin n → Curve) :
    Finset (Fin n) → ℝ → List (Fin n) → Finset (Fin n) → ℝ → Prop where
  | done (s : Finset (Fin n)) (t : ℝ) : Trace w s t [] s t
  | wait {s q : Finset (Fin n)} {l t u : ℝ} {es : List (Fin n)} : ranked w s l → l ≤ t → (∀ i, clear (w i) l t) →
      Trace w s t es q u → Trace w s l es q u
  | swap {s : Finset (Fin n)} {t : ℝ} {x y : Fin n} {es : List (Fin n)} {q : Finset (Fin n)} {u : ℝ} : Swap w s t x y →
      Trace w (insert y (s.erase x)) t es q u → Trace w s t (y :: es) q u

variable {es ds : List (Fin n)}

theorem Trace.append (a : Trace w s l es q t) (b : Trace w q t ds v u) :
    Trace w s l (es ++ ds) v u := by
  induction a with
  | done => exact b
  | wait rank lt h _ ih => exact .wait rank lt h (ih b)
  | swap step _ ih => exact .swap step (ih b)

theorem Trace.invariant (a : Trace w s l es q t) (h : repairable w s l) :
    q.card = s.card ∧ repairable w q t := by
  induction a with
  | done => exact ⟨rfl, h⟩
  | wait rank lt cell _ ih => exact ih (advance rank lt cell)
  | swap step _ ih =>
    obtain ⟨eq, rep⟩ := ih (exchange h step)
    refine ⟨?_, rep⟩
    rw [eq, Finset.card_insert_of_notMem (fun hz => step.rejected (Finset.mem_erase.mp hz).2),
      Finset.card_erase_of_mem step.selected]
    have := Finset.card_pos.mpr ⟨_, step.selected⟩
    omega

/-- A selected item already past its start cannot re-enter. If it leaves,
    its rise must already be over. This uses only the actual switch times. -/
private theorem Trace.excluded (a : Trace w s l es q t) (i : Fin n)
    (h : stop (w i) < l ∨ (start (w i) < l ∧ i ∈ s)) : i ∉ es := by
  induction a with
  | done => simp
  | wait _ lt _ _ ih =>
    apply ih
    rcases h with h | h
    · exact Or.inl (h.trans_le lt)
    · exact Or.inr ⟨h.1.trans_le lt, h.2⟩
  | @swap s t x y es q u a _ ih =>
    have ne : i ≠ y := by
      rintro rfl
      exact h.elim (fun b => (not_lt_of_ge a.rise.2) b) (fun b => a.rejected b.2)
    simp only [List.mem_cons, not_or]
    refine ⟨ne, ih ?_⟩
    rcases h with h | h
    · exact Or.inl h
    by_cases e : i = x
    · subst x
      exact Or.inl (lt_of_not_ge (fun b => a.flat ⟨h.1, b⟩))
    · exact Or.inr ⟨h.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, h.2⟩)⟩

theorem Trace.distinct (a : Trace w s l es q t) : es.Nodup := by
  induction a with
  | done => simp
  | wait _ _ _ _ ih => exact ih
  | swap step tail ih =>
    exact List.nodup_cons.mpr
      ⟨tail.excluded _ (Or.inr ⟨step.rise.1, Finset.mem_insert_self _ _⟩), ih⟩

theorem swap_bound (a : Trace w s l es q t) : es.length ≤ n := by
  rw [← List.toFinset_card_of_nodup a.distinct]
  simpa using es.toFinset.card_le_univ

/-- If a rank violation remains, the weakest flat and strongest rise
    exist, and every pair attaining these two extremes crosses strictly. -/
theorem eligible (rep : repairable w s t) (bad : ¬ ranked w s t) :
    ∃ x y, Swap w s t x y := by
  have violation : ∃ i ∈ s, ∃ j ∉ s, weight (w i) t < weight (w j) t := by
    by_contra h
    exact bad (fun i hi j hj => le_of_not_gt (fun k => h ⟨i, hi, j, hj, k⟩))
  obtain ⟨i, hi, j, hj, worse⟩ := violation
  have pair := (rep i hi j hj).resolve_left (not_le_of_gt worse)
  let flats := s.filter fun z => ¬ rising (w z) t
  let rises := Finset.univ.filter fun z => z ∉ s ∧ rising (w z) t
  have fi : i ∈ flats := Finset.mem_filter.mpr ⟨hi, pair.1⟩
  have rj : j ∈ rises := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, pair.2⟩
  obtain ⟨x, hx, low⟩ := flats.exists_min_image (fun z => weight (w z) t) ⟨i, fi⟩
  obtain ⟨y, hy, high⟩ := rises.exists_max_image (fun z => weight (w z) t) ⟨j, rj⟩
  have f := Finset.mem_filter.mp hx
  have r := (Finset.mem_filter.mp hy).2
  exact ⟨x, y, f.1, r.1, f.2, r.2, (low i fi).trans_lt (worse.trans_le (high j rj)),
    fun z hz p => low z (Finset.mem_filter.mpr ⟨hz, p⟩),
    fun z hz p => high z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, p⟩)⟩

/-- Any legal prefix at an endpoint extends to a ranked state. The global
    entrant bound supplies the induction measure for termination. -/
theorem finish (pre : Trace w s l es q t) (rep : repairable w q t) :
    ∃ ds v, Trace w q t ds v t ∧ ranked w v t := by
  suffices ∀ fuel : ℕ, n ≤ fuel + es.length → ∃ ds v, Trace w q t ds v t ∧ ranked w v t from
    this n (by omega)
  intro fuel
  induction fuel generalizing es q with
  | zero =>
    intro len
    refine ⟨[], q, .done _ _, ?_⟩
    by_contra bad
    obtain ⟨x,y,step⟩ := eligible rep bad
    have bound := swap_bound (pre.append (.swap step (.done _ _)))
    rw [List.length_append, List.length_cons] at bound
    omega
  | succ fuel ih =>
    intro len
    by_cases good : ranked w q t
    · exact ⟨[], q, .done _ _, good⟩
    obtain ⟨x,y,step⟩ := eligible rep good
    obtain ⟨ds,v,path,rank⟩ := ih (pre.append (.swap step (.done _ _))) (exchange rep step)
      (by rw [List.length_append, List.length_cons]; omega)
    exact ⟨y :: ds, v, .swap step path, rank⟩

/-- One whole interval, including the repairs at its right end. -/
theorem interval (old : ranked w s l) (lt : l ≤ t) (h : ∀ i, clear (w i) l t) :
    ∃ es q, Trace w s l es q t ∧ ranked w q t ∧ q.card = s.card := by
  obtain ⟨es,q,tr,rank⟩ := finish (.done s t) (advance old lt h)
  exact ⟨es, q, .wait old lt h tr, rank, (tr.invariant (advance old lt h)).1⟩

end Sweep.Events
