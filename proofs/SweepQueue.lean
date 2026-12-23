import SweepHeap
import SweepPlan

/- A queue may contain old keys. Delete invalid roots until a current
   minimum is visible. Only the size bound is needed as fuel. -/
namespace Sweep.Heap

variable {α β : Type} [LinearOrder β]

def trim (key : α → β) (live : α → Bool) (h : Heap α) : ℕ → Heap α
  | 0 => h
  | fuel + 1 =>
    match h.peek with
    | none => h
    | some x => if live x then h else trim key live (pop key h).1 fuel

variable {key : α → β} {h : Heap α}

theorem trim_spec (live : α → Bool) (v : Valid key h) (fuel : ℕ) (len : h.items.card ≤ fuel) :
    let q := trim key live h fuel
    Valid key q ∧ q.items.card ≤ h.items.card ∧
    (∀ x ∈ h.items, live x → x ∈ q.items) ∧ (∀ x, q.peek = some x → live x) := by
  induction fuel generalizing h with
  | zero =>
    refine ⟨v, le_rfl, fun _ hx _ => hx, ?_⟩
    intro x p
    have pos := Multiset.card_pos_iff_exists_mem.mpr ⟨x, (peek_min v p).1⟩
    omega
  | succ fuel ih =>
    simp only [trim]
    cases p : h.peek with
    | none =>
      exact ⟨v, le_rfl, fun _ hx _ => hx, fun x e => by simp [p] at e⟩
    | some x =>
      by_cases ok : live x = true
      · simp only [ite_eq_left ok]
        exact ⟨v, le_rfl, fun _ hx _ => hx, fun y e => by
          rw [show y = x by exact Option.some.inj (e.symm.trans p)]
          exact ok⟩
      · simp only [ite_eq_right ok]
        obtain ⟨vv, eq⟩ := pop_spec v p
        have size := congrArg Multiset.card eq
        rw [Multiset.card_add, Multiset.card_singleton] at size
        obtain ⟨a,b,c,d⟩ := ih vv (by omega)
        refine ⟨a, by omega, ?_, d⟩
        intro y hy yes
        rw [eq, Multiset.mem_add, Multiset.mem_singleton] at hy
        exact c y (hy.resolve_left (by rintro rfl; contradiction)) yes

end Sweep.Heap

namespace Sweep.Events
noncomputable section
open scoped Classical

variable {n : ℕ} {w : Fin n → Curve} {s : Finset (Fin n)} {t l : ℝ}

abbrev Entry (n : ℕ) := ℝ × Fin n

/-- The first queue stores selected flat scores. The second stores
    the negative intercepts of rejected rising scores. -/
structure Queues (n : ℕ) where
  flat : Heap (Entry n)
  rise : Heap (Entry n)

def flatAt (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ) (e : Entry n) :=
  e.2 ∈ s ∧ ¬ rising (w e.2) t ∧ e.1 = weight (w e.2) t

def riseAt (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ) (e : Entry n) :=
  e.2 ∉ s ∧ rising (w e.2) t ∧ e.1 = -(w e.2).g

structure Represents (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ)
    (q : Queues n) : Prop where
  flatOK : Heap.Valid Prod.fst q.flat
  riseOK : Heap.Valid Prod.fst q.rise
  flats : ∀ e, flatAt w s t e → e ∈ q.flat.items
  rises : ∀ e, riseAt w s t e → e ∈ q.rise.items

def clean (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ) (q : Queues n) (fuel : ℕ) :
    Queues n :=
  ⟨Heap.trim Prod.fst (fun e => decide (flatAt w s t e)) q.flat fuel,
   Heap.trim Prod.fst (fun e => decide (riseAt w s t e)) q.rise fuel⟩

def Queues.size (q : Queues n) := q.flat.items.card + q.rise.items.card

structure Ready (w : Fin n → Curve) (s : Finset (Fin n)) (t : ℝ)
    (q : Queues n) : Prop extends Represents w s t q where
  flatLive : ∀ x, q.flat.peek = some x → flatAt w s t x
  riseLive : ∀ y, q.rise.peek = some y → riseAt w s t y

variable {q : Queues n} {x y : Entry n} {fuel : ℕ}

theorem clean_spec (v : Represents w s t q) (bound : q.size ≤ fuel) :
    Ready w s t (clean w s t q fuel) ∧ (clean w s t q fuel).size ≤ q.size := by
  unfold Queues.size at bound
  obtain ⟨vf,cf,pf,lf⟩ := Heap.trim_spec (fun e => decide (flatAt w s t e)) v.flatOK fuel (by omega)
  obtain ⟨vr,cr,pr,lr⟩ := Heap.trim_spec (fun e => decide (riseAt w s t e)) v.riseOK fuel (by omega)
  exact ⟨⟨⟨vf,vr,fun e h => pf e (v.flats e h) (decide_eq_true h),
    fun e h => pr e (v.rises e h) (decide_eq_true h)⟩,
    fun e p => of_decide_eq_true (lf e p), fun e p => of_decide_eq_true (lr e p)⟩,
    Nat.add_le_add cf cr⟩

private theorem riser {c : Curve} (up : rising c t) : weight c t = c.g + t := by
  unfold weight
  unfold rising start stop at up
  rw [min_eq_right (by linarith [up.2]), max_eq_right (by linarith [le_max_left c.s c.g, up.1])]

def nextSwap (q : Queues n) (t : ℝ) : Option (Entry n × Entry n) := do
  let x ← q.flat.peek
  let y ← q.rise.peek
  if x.1 < t - y.1 then some (x,y) else none

private theorem roots (v : Ready w s t q) (px : q.flat.peek = some x)
    (py : q.rise.peek = some y) :
    weight (w x.2) t = x.1 ∧ weight (w y.2) t = t - y.1 ∧
    (∀ i ∈ s, ¬ rising (w i) t → weight (w x.2) t ≤ weight (w i) t) ∧
    (∀ j ∉ s, rising (w j) t → weight (w j) t ≤ weight (w y.2) t) := by
  obtain ⟨_,_,ex⟩ := v.flatLive x px
  obtain ⟨_,up,ey⟩ := v.riseLive y py
  refine ⟨ex.symm, by rw [riser up,ey]; ring, ?_, ?_⟩
  · intro i hi fi
    rw [← ex]
    exact (Heap.peek_min v.flatOK px).2 (weight (w i) t,i) (v.flats _ ⟨hi,fi,rfl⟩)
  · intro j hj rj
    have h : y.1 ≤ -(w j).g :=
      (Heap.peek_min v.riseOK py).2 (-(w j).g,j) (v.rises _ ⟨hj,rj,rfl⟩)
    rw [riser up, riser rj]
    linarith

theorem queue_swap (v : Ready w s t q) (h : nextSwap q t = some (x,y)) :
    q.flat.peek = some x ∧ q.rise.peek = some y ∧ Swap w s t x.2 y.2 := by
  cases px : q.flat.peek with
  | none => simp [nextSwap,px] at h
  | some a =>
    cases py : q.rise.peek with
    | none => simp [nextSwap,px,py] at h
    | some b =>
      by_cases cross : a.1 < t - b.1
      · simp [nextSwap,px,py,cross] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hx,fx,_⟩ := v.flatLive _ px
        obtain ⟨hy,ry,_⟩ := v.riseLive _ py
        obtain ⟨left,right,low,high⟩ := roots v px py
        exact ⟨rfl,rfl,hx,hy,fx,ry,by rw [left,right]; exact cross,low,high⟩
      · simp [nextSwap,px,py,cross] at h

theorem queue_done (v : Ready w s t q) (rep : repairable w s t)
    (stop : nextSwap q t = none) : ranked w s t := by
  by_contra bad
  obtain ⟨i,j,p⟩ := eligible rep bad
  have left := v.flats (weight (w i) t,i) ⟨p.selected,p.flat,rfl⟩
  have right := v.rises (-(w j).g,j) ⟨p.rejected,p.rise,rfl⟩
  cases px : q.flat.peek with
  | none => simp [Heap.peek_none px] at left
  | some a =>
    cases py : q.rise.peek with
    | none => simp [Heap.peek_none py] at right
    | some b =>
      obtain ⟨ea,eb,low,high⟩ := roots v px py
      have cross := (low i p.selected p.flat).trans_lt
        (p.crossed.trans_le (high j p.rejected p.rise))
      rw [ea,eb] at cross
      simp [nextSwap,px,py,cross] at stop


end
end Sweep.Events
