import SweepSchedule
import SweepDrive
import SweepTop

/- Pick the best time in one pass. The log indexes the proof, and
   the final set and perturbation are rebuilt at the saved time. -/
namespace Sweep.Events
noncomputable section

variable {n : ℕ} {w : Fin n → Curve} {a p : ℕ} {s : Finset (Fin n)}
variable {es : List (Fin n)} {log : List (Finset (Fin n) × ℝ)}

def record (w : Fin n → Curve) (a : ℕ) (saved : ℝ × ℝ) (pair : Finset (Fin n) × ℝ) :
    ℝ × ℝ :=
  let score := obj w a pair.1 pair.2
  if saved.1 < score then (score,pair.2) else saved

def winningTime (w : Fin n → Curve) (a : ℕ) (s : Finset (Fin n))
    (log : List (Finset (Fin n) × ℝ)) :=
  (log.foldl (record w a) (obj w a s 0,0)).2

private theorem record_spec (w : Fin n → Curve) (a : ℕ) (log : List (Finset (Fin n) × ℝ))
    (s : Finset (Fin n)) (t : ℝ) :
    let best := log.foldl (record w a) (obj w a s t,t)
    ∃ q, (q,best.2) ∈ (s,t) :: log ∧ best.1 = obj w a q best.2 ∧
      ∀ v u, (v,u) ∈ (s,t) :: log → obj w a v u ≤ best.1 := by
  induction log generalizing s t with
  | nil =>
    refine ⟨s,List.mem_cons_self,rfl,?_⟩
    intro v u h
    simp only [List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact le_rfl
  | cons e rest ih =>
    obtain ⟨r,l⟩ := e
    simp only [List.foldl_cons, record]
    split
    · rename_i h
      obtain ⟨q,mem,eq,high⟩ := ih r l
      refine ⟨q,List.mem_cons_of_mem _ mem,eq,?_⟩
      intro v u hu
      rcases List.mem_cons.mp hu with eq | tail
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact h.le.trans (high r l List.mem_cons_self)
      exact high v u tail
    · rename_i h
      obtain ⟨q,mem,eq,high⟩ := ih s t
      refine ⟨q,?_,eq,?_⟩
      · simp only [List.mem_cons] at mem ⊢
        exact mem.imp_right Or.inr
      intro v u hu
      rcases List.mem_cons.mp hu with first | rest
      · exact high _ _ (List.mem_cons.mpr (.inl first))
      rcases List.mem_cons.mp rest with eq | tail
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact (le_of_not_gt h).trans (high s t List.mem_cons_self)
      exact high v u (List.mem_cons_of_mem _ tail)

theorem winning_spec (run : Scan w s 0 (switches w) es log) (a : ℕ) :
    let t := winningTime w a s log
    ∃ q, (q,t) ∈ log ∧ ∀ v u, (v,u) ∈ log → obj w a v u ≤ obj w a q t := by
  have first : (s,(0 : ℝ)) ∈ log := by
    generalize hs : switches w = ts at run
    cases run <;> exact List.mem_cons_self
  obtain ⟨q,seen,eq,high⟩ := record_spec w a log s 0
  refine ⟨q,?_,fun v u vu => (high v u (List.mem_cons_of_mem _ vu)).trans_eq eq⟩
  rcases List.mem_cons.mp seen with h | h
  · exact h.symm ▸ first
  · exact h

variable (c : Fin n → Costs) (H : ℝ)

def compute (w : Fin n → Curve) (p : ℕ) (bs : List (List (Fin n))) :=
  runHeaps w (heaped_top w p 0) bs

def solveAt (w : Fin n → Curve) (p a : ℕ) (bs : List (List (Fin n))) :=
  winningTime w a (heaped_top w p 0) (compute w p bs).log

/-- The selected set together with its mode function specifies both masks.
    The constructed attack is feasible and attains the minimum worst cost. -/
theorem solveAt_spec (hp : p ≤ n) (a : ℕ) (bs : List (List (Fin n)))
    (input : List.Forall₂ (coversBatch (curves c H)) (0 :: switches (curves c H)) bs)
    (sizes : ticks bs ≤ 2*n) :
    let w := curves c H
    let t := solveAt w p a bs
    let sel := heaped_top w p t
    let attack := heaped_attack c (mode c t) sel a
    sel.card = p ∧ allowed c a attack ∧ optimal c a sel t (cost c (mode c t) sel attack) := by
  let w := curves c H
  let t := solveAt w p a bs
  obtain ⟨size,start⟩ := heaped_top_spec w p 0 hp
  obtain ⟨run, _⟩ := runHeaps_spec start input sizes
  obtain ⟨q,mem,win⟩ := winning_spec run a
  obtain ⟨len,good⟩ := heaped_top_spec w p t hp
  have opt := scan_optimal c a H run mem win _ (len.trans size.symm) good
  obtain ⟨ok,eq⟩ := heaped_optimal c a opt
  exact ⟨len,ok,eq.symm ▸ opt⟩


def batches (w : Fin n → Curve) := (agenda w).map Prod.snd

theorem batches_spec (w : Fin n → Curve) :
    List.Forall₂ (coversBatch w) (0 :: switches w) (batches w) ∧ ticks (batches w) ≤ 2*n := by
  constructor
  · rw [← agenda_schedule, batches]
    suffices ∀ xs : List (ℝ × List (Fin n)), xs ⊆ agenda w →
        List.Forall₂ (coversBatch w) (xs.map Prod.fst) (xs.map Prod.snd) from
      this _ (fun _ h => h)
    intro xs
    induction xs with
    | nil => exact fun _ => .nil
    | cons x xs ih =>
      rintro sub
      obtain ⟨l,ids⟩ := x
      exact .cons (agenda_cover (sub List.mem_cons_self))
        (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  · rw [ticks, batches, List.map_map]
    exact agenda_size w

/-- The only size hypothesis is p ≤ n. The schedule, the two heap
    repairs, the maximizing time and both reconstructions are specified. -/
theorem heap_selection (p a : ℕ) (hp : p ≤ n) :
    let w := curves c H
    let t := solveAt w p a (batches w)
    let sel := heaped_top w p t
    let attack := heaped_attack c (mode c t) sel a
    sel.card = p ∧ allowed c a attack ∧ optimal c a sel t (cost c (mode c t) sel attack) :=
  solveAt_spec c H hp a _ (batches_spec _).1 (batches_spec _).2

/-- Bounds under the explicit streaming cost model of SweepCost.
    This is not a statement about interpreter runtime or the size
    of the full mathematical log. -/
theorem heap_bounds (w : Fin n → Curve) (p : ℕ) (hp : p ≤ n) :
    let r := compute w p (batches w)
    r.entrants.length ≤ n ∧ r.log.length ≤ 2*n+1 ∧
    r.pops ≤ r.pushes ∧ r.pushes ≤ 3*n ∧
    Budget.actions n r.pushes r.pops ≤ 16*n ∧
    Budget.work n r.pushes r.pops (ticks (batches w)) r.entrants.length r.log.length ≤
      110*(n+1)*(Nat.log 2 (n+1) + 1) ∧ Budget.space n r.pushes ≤ 10*n+1 :=
  runHeaps_resources (heaped_top_spec w p 0 hp).2 (batches_spec _).1 (batches_spec _).2

end
end Sweep.Events
