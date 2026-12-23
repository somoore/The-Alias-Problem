import SweepQueue

/- A repair consumes two roots per strict exchange. The selection and
   queues are the state. Entrants are retained here for the trace proof. -/
namespace Sweep.Events
noncomputable section

variable {n : ℕ} {w : Fin n → Curve} {s : Finset (Fin n)} {t : ℝ}
variable {q : Queues n} {x y : Entry n}

def discard (q : Queues n) : Queues n :=
  ⟨(Heap.pop Prod.fst q.flat).1, (Heap.pop Prod.fst q.rise).1⟩

theorem discard_spec (v : Ready w s t q) (pick : nextSwap q t = some (x,y)) :
    Represents w (insert y.2 (s.erase x.2)) t (discard q) ∧
    (discard q).size + 2 = q.size := by
  obtain ⟨px,py,step⟩ := queue_swap v pick
  obtain ⟨vf, pf⟩ := Heap.pop_spec v.flatOK px
  obtain ⟨vr, pr⟩ := Heap.pop_spec v.riseOK py
  refine ⟨⟨vf, vr, ?_, ?_⟩, ?_⟩
  · rintro e ⟨he, fe, val⟩
    have rem := (Finset.mem_insert.mp he).resolve_left (fun h => fe (h.symm ▸ step.rise))
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp rem
    have hit := v.flats e ⟨mem, fe, val⟩
    rw [pf, Multiset.mem_add, Multiset.mem_singleton] at hit
    exact hit.resolve_left (fun h => ne (congrArg Prod.snd h))
  · rintro e ⟨out, re, val⟩
    have ne : e.2 ≠ y.2 := fun h => out (Finset.mem_insert.mpr (.inl h))
    have ne' : e.2 ≠ x.2 := fun h => step.flat (h ▸ re)
    have mem : e.2 ∉ s :=
      fun h => out (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne',h⟩))
    have hit := v.rises e ⟨mem,re,val⟩
    rw [pr, Multiset.mem_add, Multiset.mem_singleton] at hit
    exact hit.resolve_left (fun h => ne (congrArg Prod.snd h))
  · simp only [Queues.size,discard,pf,pr,Multiset.card_add,Multiset.card_singleton]
    omega

structure Repaired (n : ℕ) where
  chosen : Finset (Fin n)
  queues : Queues n
  entrants : List (Fin n)

def repair (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ) (q : Queues n) : ℕ → Repaired n
  | 0 => ⟨s,q,[]⟩
  | fuel + 1 =>
    let r := clean w s t q (fuel+1)
    match nextSwap r t with
    | none => ⟨s,r,[]⟩
    | some (x,y) =>
      let u := repair w (insert y.2 (s.erase x.2)) t (discard r) fuel
      ⟨u.chosen, u.queues, y.2 :: u.entrants⟩

/-- Fuel is only an upper bound. If it runs out, both queues are empty.
    No tie is exchanged. Remaining roots after the loop can be stale. -/
theorem repair_spec (v : Represents w s t q) (rep : repairable w s t)
    (fuel : ℕ) (cap : q.size ≤ fuel) :
    let u := repair w s t q fuel
    Trace w s t u.entrants u.chosen t ∧ ranked w u.chosen t ∧
    Represents w u.chosen t u.queues ∧ u.queues.size + 2 * u.entrants.length ≤ q.size := by
  induction fuel generalizing q s with
  | zero =>
    refine ⟨.done _ _, ?_, v, le_rfl⟩
    by_contra bad
    obtain ⟨i,j,p⟩ := eligible rep bad
    have hit := v.flats (weight (w i) t,i) ⟨p.selected,p.flat,rfl⟩
    have pos := Multiset.card_pos_iff_exists_mem.mpr ⟨_,hit⟩
    unfold Queues.size at cap
    omega
  | succ fuel ih =>
    obtain ⟨ready, small⟩ := clean_spec v cap
    simp only [repair]
    cases pick : nextSwap (clean w s t q (fuel+1)) t with
    | none => exact ⟨.done _ _, queue_done ready rep pick, ready.toRepresents, small⟩
    | some p =>
      obtain ⟨x,y⟩ := p
      have swap := (queue_swap ready pick).2.2
      obtain ⟨vv, size⟩ := discard_spec ready pick
      obtain ⟨tr, rank, good, len⟩ := ih vv (exchange rep swap) (by omega)
      refine ⟨.swap swap tr, rank, good, ?_⟩
      simp only [List.length_cons]
      omega

end
end Sweep.Events
