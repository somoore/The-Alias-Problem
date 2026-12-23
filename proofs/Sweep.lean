import Std

/-!
Unit-charge robust selection. Natural numbers represent exact scores in a
common unit. An attack picks occurrences, so equal losses count separately.
The proofs check the threshold reduction and local sweep invariants.
-/
namespace Sweep

def descending (xs : List Nat) := xs.mergeSort (fun x y => decide (x ≥ y))
def top (a : Nat) (xs : List Nat) := ((descending xs).take a).sum

/-- Reordering followed by a cut chooses at most a occurrences. -/
def Feasible (a : Nat) (xs ys : List Nat) : Prop :=
  ys.length ≤ a ∧ ∃ zs, (ys ++ zs).Perm xs

def excess (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x - t) + excess t xs

def charge (a t : Nat) (xs : List Nat) := a * t + excess t xs

private theorem excess_perm (t : Nat) {xs ys : List Nat} (p : xs.Perm ys) :
    excess t xs = excess t ys := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [excess, ih]
  | swap x y l => simp only [excess]; omega
  | trans _ _ h k => exact h.trans k

private theorem excess_append (t : Nat) (xs ys : List Nat) :
    excess t (xs ++ ys) = excess t xs + excess t ys := by
  induction xs with
  | nil => simp [excess]
  | cons x xs ih => simp only [List.cons_append, excess, ih, Nat.add_assoc]

private theorem bounded (t : Nat) (ys : List Nat) :
    ys.sum ≤ ys.length * t + excess t ys := by
  induction ys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul, excess]
    omega

theorem weakDuality {a : Nat} {xs ys : List Nat} (h : Feasible a xs ys) (t : Nat) :
    ys.sum ≤ charge a t xs := by
  obtain ⟨size,zs,p⟩ := h
  unfold charge
  rw [← excess_perm t p, excess_append]
  have := Nat.mul_le_mul_right t size
  have := bounded t ys
  omega

private theorem exactCharge {ys : List Nat} {t : Nat} (h : ∀ x ∈ ys, t ≤ x) :
    ys.sum = ys.length * t + excess t ys := by
  induction ys with
  | nil => simp [excess]
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul, excess]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem noExcess {zs : List Nat} {t : Nat} (h : ∀ z ∈ zs, z ≤ t) :
    excess t zs = 0 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [excess, ih (fun x hx => h x (by simp [hx]))]
    have := h z (by simp)
    omega

private theorem splitSorted (a : Nat) (xs : List Nat) :
    ∃ ys zs : List Nat, (ys ++ zs).Perm xs ∧ ys.sum = top a xs ∧
      ys.length ≤ a ∧ (zs ≠ [] → ys.length = a) ∧
      (ys ++ zs).Pairwise (· ≥ ·) := by
  refine ⟨(descending xs).take a, (descending xs).drop a, ?_, rfl, ?_, ?_, ?_⟩
  · rw [List.take_append_drop]
    exact List.mergeSort_perm _ _
  · rw [List.length_take]; omega
  · intro h
    have : a ≤ (descending xs).length := by
      apply Classical.byContradiction
      intro h'
      exact h (List.drop_eq_nil_of_le (by omega))
    rw [List.length_take, Nat.min_eq_left this]
  · rw [List.take_append_drop]
    exact (List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≥ y))
      (by simp; omega) (by simp; omega) xs).imp (by simp)

/-- Includes empty lists, tied cutoffs, zero budget and excess budget. -/
theorem threshold (a : Nat) (xs : List Nat) :
    (∃ ys, Feasible a xs ys ∧ ys.sum = top a xs) ∧
    (∀ ys, Feasible a xs ys → ys.sum ≤ top a xs) ∧
    (∀ t, top a xs ≤ charge a t xs) ∧
    (∃ t, (t = 0 ∨ t ∈ xs) ∧ top a xs = charge a t xs) := by
  obtain ⟨ys,zs,p,eq,size,fill,sorted⟩ := splitSorted a xs
  have feasible : Feasible a xs ys := ⟨size,zs,p⟩
  have cut : ∃ t, (t = 0 ∨ t ∈ xs) ∧ top a xs = charge a t xs := by
    rw [List.pairwise_append] at sorted
    cases zs with
    | nil =>
      refine ⟨0, Or.inl rfl, ?_⟩
      unfold charge
      rw [← eq, ← excess_perm 0 p, List.append_nil,
        exactCharge (ys := ys) (t := 0) (by simp)]
      simp
    | cons z zs =>
      refine ⟨z, Or.inr (p.mem_iff.mp (by simp)), ?_⟩
      have low : ∀ x ∈ z :: zs, x ≤ z := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp sorted.2.1).1 x hx
      have high : ∀ y ∈ ys, z ≤ y := fun y hy => sorted.2.2 y hy z (by simp)
      unfold charge
      rw [← eq, ← excess_perm z p, excess_append, noExcess low, exactCharge high,
        fill (by simp), Nat.add_zero]
  refine ⟨⟨ys,feasible,eq⟩, ?_, ?_, cut⟩
  · intro us h
    obtain ⟨t,_,e⟩ := cut
    rw [e]
    exact weakDuality h t
  · intro t
    rw [← eq]
    exact weakDuality feasible t

/-- Protected score s, ordinary score f, degraded score g. -/
structure Item where
  s : Nat
  f : Nat
  g : Nat

def weight (i : Item) (t : Nat) := max i.s (min i.f (i.g + t))

theorem clipped (i : Item) (t : Nat) :
    max i.s (i.f - (i.f - i.g - t)) = weight i t := by
  unfold weight
  omega

/-- A segment's base is its constant value or its rising intercept. -/
structure Segment where
  base : Nat
  rise : Bool

def value (x : Segment) (t : Nat) := x.base + if x.rise then t else 0

/-- No start or stop strictly between the two times. -/
def Unbroken (i : Item) (l r : Nat) : Prop :=
  let h := max i.s i.g
  i.f ≤ h ∨ ((h - i.g ≤ l ∨ r ≤ h - i.g) ∧ (i.f - i.g ≤ l ∨ r ≤ i.f - i.g))

theorem segment {i : Item} {l r : Nat} (h : Unbroken i l r) :
    ∃ x, ∀ t, l ≤ t → t ≤ r → weight i t = value x t := by
  unfold Unbroken at h
  by_cases a : i.f ≤ max i.s i.g ∨ i.f - i.g ≤ l
  · refine ⟨⟨max i.s i.f, false⟩, ?_⟩
    intro t left right
    simp only [weight, value, Bool.false_eq_true, ite_false]
    omega
  by_cases b : r ≤ max i.s i.g - i.g
  · refine ⟨⟨max i.s i.g, false⟩, ?_⟩
    intro t left right
    simp only [weight, value, Bool.false_eq_true, ite_false]
    omega
  · refine ⟨⟨i.g, true⟩, ?_⟩
    intro t left right
    simp only [weight, value, ite_true]
    omega

def objective (xs : List Item) (a t : Nat) : Int :=
  ↑(xs.map (fun i => weight i t)).sum - (a : Int) * t

private theorem affine {xs : List Item} {l r : Nat}
    (h : ∀ i ∈ xs, Unbroken i l r) :
    ∃ b m : Int, ∀ t : Nat, l ≤ t → t ≤ r →
      ((xs.map (fun i => weight i t)).sum : Int) = b + m * t := by
  induction xs with
  | nil => exact ⟨0,0,by simp⟩
  | cons i xs ih =>
    obtain ⟨b,m,e⟩ := ih (fun j hj => h j (by simp [hj]))
    obtain ⟨⟨c,s⟩,f⟩ := segment (h i (by simp))
    refine ⟨c+b,(if s then 1 else 0)+m, ?_⟩
    intro t left right
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, f t left right,
      e t left right, value, Int.add_mul]
    cases s <;> simp <;> omega

/-- Apply to a subset attaining the top score at any interior time. -/
theorem endpoints {xs : List Item} {l t r : Nat} (a : Nat)
    (h : ∀ i ∈ xs, Unbroken i l r) (left : l ≤ t) (right : t ≤ r) :
    objective xs a t ≤ max (objective xs a l) (objective xs a r) := by
  obtain ⟨b,m,e⟩ := affine h
  have lr := Nat.le_trans left right
  have formula (u : Nat) (p : l ≤ u) (q : u ≤ r) :
      objective xs a u = b + (m - ↑a) * u := by
    rw [objective, e u p q, Int.sub_mul]
    omega
  rw [formula t left right, formula l (Nat.le_refl _) lr, formula r lr (Nat.le_refl _)]
  rcases Int.le_total 0 (m - ↑a) with pos | neg
  · have := Int.mul_le_mul_of_nonneg_left (show (t : Int) ≤ r by omega) pos
    omega
  · have := Int.mul_le_mul_of_nonpos_left neg (show (l : Int) ≤ t by omega)
    omega

/-- Selected and rejected segments at a fixed time. Ties stay in place. -/
def Ranked (s r : List Segment) (t : Nat) : Prop :=
  ∀ x ∈ s, ∀ y ∈ r, value y t ≤ value x t

/-- The only possible violation is a rejected rise overtaking a selected flat. -/
def Repairable (s r : List Segment) (t : Nat) : Prop :=
  ∀ x ∈ s, ∀ y ∈ r, value y t ≤ value x t ∨ (x.rise = false ∧ y.rise = true)

theorem advance {s r : List Segment} {l t : Nat} (old : Ranked s r l)
    (h : l ≤ t) : Repairable s r t := by
  intro x hx y hy
  have bound := old x hx y hy
  cases ex : x.rise <;> cases ey : y.rise <;> simp [value, ex, ey] at * <;> omega

/-- Exchanging the weakest selected flat f for the highest rejected rise m
    preserves the repair invariant. The retired flat is dominated by every
    selected item at that instant, even if more exchanges are pending. -/
theorem exchange {s r : List Segment} {t : Nat} {f m : Segment}
    (h : Repairable (f :: s) (m :: r) t)
    (weakest : ∀ x ∈ s, x.rise = false → value f t ≤ value x t)
    (strongest : ∀ y ∈ r, y.rise = true → value y t ≤ value m t)
    (crossed : value f t < value m t) :
    Repairable (m :: s) (f :: r) t ∧
      (∀ x ∈ m :: s, value f t ≤ value x t) ∧
      (∀ y ∈ f :: r, value y t ≤ value m t) ∧ f.rise = false ∧ m.rise = true := by
  have low : ∀ x ∈ m :: s, value f t ≤ value x t := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    rcases h x (by simp [hx]) m (by simp) with bound | pair
    · omega
    · exact weakest x hx pair.1
  have high : ∀ y ∈ f :: r, value y t ≤ value m t := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    rcases h f (by simp) y (by simp [hy]) with bound | pair
    · omega
    · exact strongest y hy pair.2
  refine ⟨?_, low, high, (h f (by simp) m (by simp)).resolve_left (by omega)⟩
  intro x hx y hy
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl (high y hy)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Or.inl (low x (by simp [hx]))
  exact h x (by simp [hx]) y (by simp [hy])

theorem repaired {s r : List Segment} {t : Nat} (h : Repairable s r t)
    (stop : ∀ x ∈ s, x.rise = false → ∀ y ∈ r, y.rise = true → value y t ≤ value x t) :
    Ranked s r t := by
  intro x hx y hy
  exact (h x hx y hy).elim id (fun pair => stop x hx pair.1 y hy pair.2)

/-- Project a sweep onto changes in its selected list. Events that leave
    this list unchanged can be omitted. Indices count swaps and selected
    ramp stops. A permutation brings any affected occurrence to the front. -/
inductive Traffic : List Segment → Nat → Nat → Prop where
  | done (s) : Traffic s 0 0
  | perm {s u swaps stops} : s.Perm u → Traffic u swaps stops → Traffic s swaps stops
  | swap {s swaps stops f g} :
      Traffic (⟨g,true⟩ :: s) swaps stops → Traffic (⟨f,false⟩ :: s) (swaps+1) stops
  | start {s swaps stops f g} :
      Traffic (⟨g,true⟩ :: s) swaps stops → Traffic (⟨f,false⟩ :: s) swaps stops
  | stop {s swaps stops f g} :
      Traffic (⟨f,false⟩ :: s) swaps stops → Traffic (⟨g,true⟩ :: s) swaps (stops+1)

def flats (s : List Segment) := (s.filter (fun x => !x.rise)).length

theorem potential {s swaps stops} (trace : Traffic s swaps stops) :
    swaps ≤ flats s + stops := by
  induction trace with
  | done => omega
  | perm p _ ih =>
    unfold flats
    rw [(p.filter _).length_eq]
    exact ih
  | swap _ ih | start _ ih | stop _ ih =>
    simp [flats] at *
    omega

/-- A sweep with p initial selections and at most n selected stops
    performs at most p+n strict exchanges. -/
theorem exchangeBound {s swaps stops p n} (trace : Traffic s swaps stops)
    (size : s.length = p) (count : stops ≤ n) : swaps ≤ p + n := by
  have bound := potential trace
  have : flats s ≤ s.length := List.length_filter_le _ _
  omega

end Sweep
#print axioms Sweep.threshold
#print axioms Sweep.clipped
#print axioms Sweep.segment
#print axioms Sweep.endpoints
#print axioms Sweep.advance
#print axioms Sweep.exchange
#print axioms Sweep.repaired
#print axioms Sweep.exchangeBound
