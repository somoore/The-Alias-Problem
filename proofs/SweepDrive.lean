import SweepRefresh
import SweepRepair
import SweepCost

/- Drive both priority queues through the sorted endpoints. The batches
   and snapshot log are mathematical data. Count changes in queue size
   only in monotone phases: refresh only inserts, repair only removes. -/
namespace Sweep.Events
noncomputable section

structure Run (n : ℕ) where
  entrants : List (Fin n)
  log : List (Finset (Fin n) × ℝ)
  pushes : ℕ
  pops : ℕ

variable {n : ℕ} {w : Fin n → Curve} {l : ℝ} {s : Finset (Fin n)}
    {q : Queues n} {ts : List ℝ}

def drive (w : Fin n → Curve) (s : Finset (Fin n)) (l : ℝ) (q : Queues n) :
    List ℝ → List (List (Fin n)) → Run n
  | [], _ | _ :: _, [] => ⟨[],[(s,l)],0,0⟩
  | t :: ts, ids :: more =>
    let r := refresh w s t q ids
    let u := repair w s t r (3*n)
    let rest := drive w u.chosen t u.queues ts more
    ⟨u.entrants ++ rest.entrants, (s,l) :: rest.log,
     (r.size - q.size) + rest.pushes, (r.size - u.queues.size) + rest.pops⟩

def ticks (batches : List (List (Fin n))) := (batches.map List.length).sum

def coversBatch (w : Fin n → Curve) (t : ℝ) (ids : List (Fin n)) :=
  ∀ i ∈ changes w t, i ∈ ids

theorem drive_spec {bs : List (List (Fin n))} (valid : Represents w s l q) (rank : ranked w s l) (pos : 0 ≤ l)
    (ord : (l :: ts).Pairwise (· < ·)) (cv : covers w l ts)
    (input : List.Forall₂ (coversBatch w) (l :: ts) bs)
    (space : q.size + ticks bs ≤ 3*n) :
    let r := drive w s l q ts bs
    Scan w s l ts r.entrants r.log ∧ r.pushes ≤ ticks bs ∧
    r.pops ≤ q.size + r.pushes ∧ 2*r.entrants.length ≤ r.pops := by
  induction ts generalizing s l q bs with
  | nil =>
    refine ⟨.last rank ?_, Nat.zero_le _, Nat.zero_le _, by simp [drive]⟩
    intro i
    exact le_of_not_gt (fun h => List.not_mem_nil ((cv i).2 h))
  | cons t ts ih =>
    obtain ⟨prior,rest⟩ := List.pairwise_cons.mp ord
    have lt := prior t (by simp)
    have sep (a : ℝ) (e : l < a → a ∈ t :: ts) : a ≤ l ∨ t ≤ a := by
      rcases le_or_gt a l with le | gt
      · exact Or.inl le
      rcases List.mem_cons.mp (e gt) with rfl | ha
      · exact Or.inr le_rfl
      · exact Or.inr ((List.pairwise_cons.mp rest).1 a ha).le
    have cell : ∀ i, clear (w i) l t := fun i =>
      ⟨pos, Or.inr ⟨sep _ (cv i).1, sep _ (cv i).2⟩⟩
    have nextCover : covers w t ts := by
      intro i
      constructor
      · intro h
        exact (List.mem_cons.mp ((cv i).1 (lt.trans h))).resolve_left h.ne'
      · intro h
        exact (List.mem_cons.mp ((cv i).2 (lt.trans h))).resolve_left h.ne'
    cases input with
    | @cons _ ids _ more cover covers =>
      have batch : ticks (ids :: more) = ids.length + ticks more := by simp [ticks]
      obtain ⟨cleanState, bound⟩ :=
        refresh_spec valid lt cell cover
      obtain ⟨path, rankedNext, rep, shrink⟩ :=
        repair_spec cleanState (advance rank lt.le cell) (3*n) (by omega)
      obtain ⟨tail, pushes, pops, used⟩ :=
        ih rep rankedNext (pos.trans lt.le) rest nextCover covers (by omega)
      simp only [drive, List.length_append]
      exact ⟨.next rank lt.le cell path tail, by omega, by omega, by omega⟩


theorem strict_schedule (w : Fin n → Curve) : (0 :: switches w).Pairwise (· < ·) := by
  have nd : (0 :: switches w).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h
      exact lt_irrefl _ (Finset.mem_filter.mp ((Finset.mem_sort _).mp h)).2
    · exact Finset.sort_nodup _ _
  exact ((schedule w).1.and nd).imp (fun h => lt_of_le_of_ne h.1 h.2)

/-- A ranked initial set suffices, with arbitrary tie breaking. -/
def runHeaps (w : Fin n → Curve) (s : Finset (Fin n)) (bs : List (List (Fin n))) : Run n :=
  let q := initial w s
  let r := drive w s 0 q (switches w) bs
  { r with pushes := q.size + r.pushes }

theorem runHeaps_spec {bs : List (List (Fin n))} (rank : ranked w s 0)
    (input : List.Forall₂ (coversBatch w) (0 :: switches w) bs) (sizes : ticks bs ≤ 2*n) :
    let r := runHeaps w s bs
    Scan w s 0 (switches w) r.entrants r.log ∧
    r.pushes ≤ n + ticks bs ∧ r.pops ≤ r.pushes ∧
    2*r.entrants.length ≤ r.pops := by
  obtain ⟨valid,size⟩ := initial_spec w s
  obtain ⟨run,ins,outs,paid⟩ := drive_spec valid rank le_rfl (strict_schedule w)
    (schedule w).2 input (by omega)
  exact ⟨run, Nat.add_le_add size ins, outs, paid⟩


/-- Charge the count changes of the two queues, including deletions
    of stale entries. The budget is for streaming the mathematical log. -/
theorem runHeaps_resources {bs : List (List (Fin n))} (rank : ranked w s 0)
    (input : List.Forall₂ (coversBatch w) (0 :: switches w) bs) (sizes : ticks bs ≤ 2*n) :
    let r := runHeaps w s bs
    r.entrants.length ≤ n ∧ r.log.length ≤ 2*n+1 ∧
    r.pops ≤ r.pushes ∧ r.pushes ≤ 3*n ∧
    Budget.actions n r.pushes r.pops ≤ 16*n ∧
    Budget.work n r.pushes r.pops (ticks bs) r.entrants.length r.log.length ≤
      110*(n+1)*(Nat.log 2 (n+1) + 1) ∧ Budget.space n r.pushes ≤ 10*n+1 := by
  obtain ⟨run, pins, pout, _⟩ := runHeaps_spec rank input sizes
  have ⟨_, count, len⟩ := run.cost
  have times := switch_bound w
  exact ⟨count, by omega, pout, by omega, run.resources pins pout sizes⟩

end
end Sweep.Events
