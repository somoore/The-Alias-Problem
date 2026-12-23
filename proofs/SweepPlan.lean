import SweepOptimal
import Mathlib.Algebra.Order.Archimedean.Real.Basic
/-!
Single-family selection with a unit charge per positive increase.
An item in the selected set has exactly one mode. A true bit indicates
uncertain cost. Increases may take any real value up to their bound.
-/
namespace Sweep.Events

open scoped Classical
noncomputable section
variable {n : ℕ} {a p : ℕ} {l t : ℝ} {s q : Finset (Fin n)}

def surcharge (d : Fin n → ℝ) (a : ℕ) (t : ℝ) :=
  (a : ℝ) * t + ∑ i, max 0 (d i - t)

/-- A support of at most a entries attains the threshold expression.
    For large a take every entry and threshold zero. Otherwise take the
    largest excluded loss as the threshold, including ties. -/
theorem cutoff (d : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ d i) (a : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ b : Finset (Fin n), b.card ≤ a ∧
      ∑ i ∈ b, d i = surcharge d a t := by
  obtain ⟨b, size, ranked⟩ := choose_top d (min_le_right a n)
  have tm : ∃ t : ℝ, 0 ≤ t ∧ (t = 0 ∨ b.card = a) ∧
      (∀ i ∈ b, t ≤ d i) ∧ ∀ i ∉ b, d i ≤ t := by
    by_cases ext : bᶜ.Nonempty
    · obtain ⟨j, hj, high⟩ := bᶜ.exists_max_image d ext
      have small := Finset.card_pos.mpr ext
      rw [Finset.card_compl, Fintype.card_fin] at small
      exact ⟨d j, nonneg j, Or.inr (by omega), fun i hi => ranked i hi j (Finset.mem_compl.mp hj),
        fun i hi => high i (Finset.mem_compl.mpr hi)⟩
    · exact ⟨0, le_rfl, Or.inl rfl, fun i _ => nonneg i, fun i hi =>
        (ext ⟨i, Finset.mem_compl.mpr hi⟩).elim⟩
  obtain ⟨t, t0, full, high, low⟩ := tm
  refine ⟨t, t0, b, by omega, ?_⟩
  have outside : ∑ i ∈ bᶜ, max 0 (d i - t) = 0 :=
    Finset.sum_eq_zero fun i hi => max_eq_left (sub_nonpos.mpr (low i (Finset.mem_compl.mp hi)))
  have inside : ∑ i ∈ b, max 0 (d i - t) = ∑ i ∈ b, (d i - t) :=
    Finset.sum_congr rfl fun i hi => max_eq_right (sub_nonneg.mpr (high i hi))
  unfold surcharge
  rw [← Finset.sum_compl_add_sum b, outside, inside, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  rcases full with rfl | h
  · simp
  · rw [h]; linarith

/-- Arbitrary increases carried by a support of size at most a. -/
theorem support_bound {d z : Fin n → ℝ} {b : Finset (Fin n)}
    (size : b.card ≤ a) (bound : ∀ i, z i ≤ d i) (ht : 0 ≤ t) :
    ∑ i ∈ b, z i ≤ surcharge d a t := by
  have each : ∑ i ∈ b, z i ≤ ∑ i ∈ b, (t + max 0 (d i - t)) :=
    Finset.sum_le_sum (fun i _ => by linarith [bound i, le_max_right (0 : ℝ) (d i - t)])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at each
  exact each.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) ht)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ b) (fun _ _ _ => le_max_left _ _)))

structure Costs where
  fixed : ℝ
  nominal : ℝ
  dev : ℝ
  nonneg : 0 ≤ dev

def curves (c : Fin n → Costs) (H : ℝ) (i : Fin n) : Curve :=
  ⟨H - (c i).fixed, H - (c i).nominal, H - (c i).nominal - (c i).dev⟩

variable (c : Fin n → Costs) (m : Fin n → Bool)

def base (i : Fin n) : ℝ := if m i then (c i).nominal else (c i).fixed

def exposed (s : Finset (Fin n)) (i : Fin n) :=
  if i ∈ s ∧ m i then (c i).dev else 0

def allowed (a : ℕ) (δ : Fin n → ℝ) :=
  (∀ i, 0 ≤ δ i ∧ δ i ≤ (c i).dev) ∧ (Finset.univ.filter fun i => 0 < δ i).card ≤ a

def cost (s : Finset (Fin n)) (δ : Fin n → ℝ) :=
  (∑ i ∈ s, base c m i) + ∑ i ∈ s, if m i then δ i else 0

def price (a : ℕ) (s : Finset (Fin n)) (t : ℝ) :=
  (∑ i ∈ s, base c m i) + surcharge (exposed c m s) a t

private theorem full_cost (s : Finset (Fin n)) (δ : Fin n → ℝ) :
    cost c m s δ = (∑ i ∈ s, base c m i) + ∑ i, if i ∈ s ∧ m i then δ i else 0 := by
  have split (i : Fin n) : (if i ∈ s ∧ m i then δ i else 0) =
      if i ∈ s then (if m i then δ i else 0) else 0 := by split_ifs <;> grind
  simp only [cost, split, Finset.sum_ite_mem, Finset.univ_inter]

theorem cost_bound {δ : Fin n → ℝ} (ok : allowed c a δ) (ht : 0 ≤ t) :
    cost c m s δ ≤ price c m a s t := by
  let z := fun i => if i ∈ s ∧ m i then δ i else 0
  let b := Finset.univ.filter fun i => 0 < δ i
  have restricted : ∑ i, z i = ∑ i ∈ b, z i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ out
    have eq : δ i = 0 := le_antisymm
      (le_of_not_gt (fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))) (ok.1 i).1
    simp [z, eq]
  have bound : ∀ i, z i ≤ exposed c m s i := by
    intro i
    unfold z exposed
    split
    · exact (ok.1 i).2
    · exact le_rfl
  rw [full_cost, price]
  exact add_le_add le_rfl (restricted.le.trans (support_bound ok.2 bound ht))

theorem cost_attained (a : ℕ) (s : Finset (Fin n)) :
    ∃ t, 0 ≤ t ∧ ∃ δ, allowed c a δ ∧ cost c m s δ = price c m a s t := by
  have pos (i) : 0 ≤ exposed c m s i := by
    unfold exposed
    split
    · exact (c i).nonneg
    · exact le_rfl
  obtain ⟨t, ht, b, size, exactB⟩ := cutoff _ pos a
  let δ := fun i => if i ∈ b then (c i).dev else 0
  refine ⟨t, ht, δ, ⟨?_, ?_⟩, ?_⟩
  · intro i
    by_cases h : i ∈ b <;> simp [δ, h, (c i).nonneg]
  · apply le_trans (Finset.card_le_card ?_) size
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    by_contra no
    simp [δ, no] at h
  · have eq (i) : (if i ∈ s ∧ m i then δ i else 0) =
        if i ∈ b then exposed c m s i else 0 := by
      unfold δ exposed
      split_ifs <;> rfl
    simp only [full_cost, price, eq, Finset.sum_ite_mem, Finset.univ_inter, exactB]

/-- Choose the cheaper mode after thresholding. Break ties in favor of fixed cost. -/
def mode (t : ℝ) (i : Fin n) : Bool :=
  decide ((c i).nominal + max 0 ((c i).dev - t) < (c i).fixed)

private theorem price_sum (a : ℕ) (s : Finset (Fin n)) (H : ℝ) (ht : 0 ≤ t) :
    price c m a s t + obj (curves c H) a s t =
    ∑ i ∈ s, (base c m i + max 0 (exposed c m s i - t) + weight (curves c H i) t) := by
  have restrict : (∑ i ∈ s, max 0 (exposed c m s i - t)) =
      ∑ i, max 0 (exposed c m s i - t) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [exposed, hi, false_and, ite_false]
    exact max_eq_left (sub_nonpos.mpr ht)
  unfold price surcharge obj
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, restrict]
  linarith

private theorem weight_eq (H t : ℝ) (i : Fin n) :
    weight (curves c H i) t =
      H - min (c i).fixed ((c i).nominal + max 0 ((c i).dev - t)) := by
  unfold weight curves
  dsimp
  grind

theorem price_lower (a : ℕ) (s : Finset (Fin n)) (H : ℝ) (ht : 0 ≤ t) :
    s.card * H ≤ price c m a s t + obj (curves c H) a s t := by
  rw [price_sum c m a s H ht, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  rw [weight_eq]
  simp only [base, exposed, hi, true_and]
  split <;> grind

theorem price_exact (a : ℕ) (s : Finset (Fin n)) (H : ℝ) (ht : 0 ≤ t) :
    price c (mode c t) a s t + obj (curves c H) a s t = s.card * H := by
  rw [price_sum c _ a s H ht, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  rw [weight_eq]
  simp only [base, exposed, hi, true_and, mode, decide_eq_true_eq]
  split <;> grind

/-- At a maximizing threshold, the recovered plan has worst cost exactly
    pH minus the saved objective. Every other p-set and mode assignment
    permits an attack costing at least this much. -/
def optimal (a : ℕ) (s : Finset (Fin n)) (t value : ℝ) : Prop :=
  (∀ δ, allowed c a δ → cost c (mode c t) s δ ≤ value) ∧
  (∃ δ, allowed c a δ ∧ cost c (mode c t) s δ = value) ∧
  ∀ q : Finset (Fin n), q.card = s.card → ∀ m : Fin n → Bool,
    ∃ δ, allowed c a δ ∧ value ≤ cost c m q δ

theorem recover (H : ℝ) (ht : 0 ≤ t)
    (best : ∀ q : Finset (Fin n), q.card = s.card → ∀ u, 0 ≤ u →
      obj (curves c H) a q u ≤ obj (curves c H) a s t) :
    optimal c a s t (s.card * H - obj (curves c H) a s t) := by
  have upper (δ) (ok : allowed c a δ) :
      cost c (mode c t) s δ ≤ s.card * H - obj (curves c H) a s t := by
    have exactP := price_exact c a s H ht
    linarith [cost_bound (s := s) c (mode c t) ok ht]
  have lower (q : Finset (Fin n)) (eq : q.card = s.card) (m : Fin n → Bool) :
      ∃ δ, allowed c a δ ∧ s.card * H - obj (curves c H) a s t ≤ cost c m q δ := by
    obtain ⟨u, hu, δ, ok, exactP⟩ := cost_attained c m a q
    have bound := price_lower c m a q H hu
    rw [eq] at bound
    exact ⟨δ, ok, by linarith [best q eq u hu]⟩
  obtain ⟨δ, ok, lo⟩ := lower s rfl (mode c t)
  exact ⟨upper, ⟨δ, ok, le_antisymm (upper δ ok) lo⟩, lower⟩

variable {w : Fin n → Curve} {ts : List ℝ} {es : List (Fin n)}
  {log : List (Finset (Fin n) × ℝ)}

theorem Scan.record (run : Scan w s l ts es log) (seen : (q,t) ∈ log) :
    q.card = s.card ∧ l ≤ t ∧ ranked w q t := by
  induction run with
  | last rank _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp seen)
    exact ⟨rfl, le_rfl, rank⟩
  | next rank lt cell tr _ ih =>
    rcases List.mem_cons.mp seen with e | e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨rfl, le_rfl, rank⟩
    obtain ⟨size, time, good⟩ := ih e
    exact ⟨size.trans (tr.invariant (advance rank lt cell)).1, lt.trans time, good⟩

/-- Any highest-scoring snapshot works. Re-sorting at that time may break
    ties differently, as long as the new set is ranked and has size p. -/
theorem scan_optimal (a : ℕ) (H : ℝ) (run : Scan (curves c H) s 0 ts es log)
    (seen : (q,t) ∈ log)
    (winner : ∀ v u, (v,u) ∈ log → obj (curves c H) a v u ≤ obj (curves c H) a q t)
    (r : Finset (Fin n)) (size : r.card = s.card) (rank : ranked (curves c H) r t) :
    optimal c a r t (s.card * H - obj (curves c H) a r t) := by
  obtain ⟨g,u,inLog,_,_,_,high⟩ := run.best a
  have snap := run.record seen
  rw [← size]
  apply recover c H snap.2.1
  intro v eq x pos
  exact (high v (eq.trans size) x pos).trans
    ((winner g u inLog).trans (ranked_obj a rank (snap.1.trans size.symm)))

/-- Full mathematical sweep. No assumptions on ties, p=0 or a exceeding n.
    There is a legal scan. Each legal scan has the stated event and exchange
    bounds and contains a snapshot attaining the optimal worst cost. -/
theorem selection (a : ℕ) (H : ℝ) (size : p ≤ n) :
    (∃ s es log, s.card = p ∧ Scan (curves c H) s 0 (switches (curves c H)) es log) ∧
    ∀ s es log, s.card = p → Scan (curves c H) s 0 (switches (curves c H)) es log →
      es.length ≤ n ∧ log.length ≤ 2*n + 1 ∧
      ∃ q t, (q,t) ∈ log ∧ q.card = p ∧
        (∀ r u, (r,u) ∈ log → obj (curves c H) a r u ≤ obj (curves c H) a q t) ∧
        optimal c a q t (p * H - obj (curves c H) a q t) := by
  refine ⟨run_exists _ size, ?_⟩
  intro s es log card run
  obtain ⟨_,count,len⟩ := run.cost
  have bound := switch_bound (curves c H)
  obtain ⟨q,t,seen,ht,eq,_,high⟩ := run.best a
  refine ⟨count, by omega, q, t, seen, eq.trans card, ?_, ?_⟩
  · intro r u inLog
    obtain ⟨cs, time, _⟩ := run.record inLog
    exact high r cs u time
  · rw [← card, ← eq]
    exact recover c H ht (fun r e => high r (e.trans eq))

theorem floor_budget (δ : Fin n → ℝ) {Γ : ℝ} (h : 0 ≤ Γ) :
    allowed c ⌊Γ⌋₊ δ ↔ (∀ i, 0 ≤ δ i ∧ δ i ≤ (c i).dev) ∧
      ((Finset.univ.filter fun i => 0 < δ i).card : ℝ) ≤ Γ := by
  rw [allowed, Nat.le_floor_iff h]

def discrete (a : ℕ) (δ : Fin n → ℝ) :=
  (∀ i, δ i = 0 ∨ δ i = (c i).dev) ∧
  (Finset.univ.filter fun i => δ i = (c i).dev).card ≤ a

/-- With positive deviations, charging each full increase and permitting
    only the two endpoints gives the same worst-cost test for every plan. -/
theorem endpoint_iff (pos : ∀ i, 0 < (c i).dev) (s : Finset (Fin n)) (a : ℕ) (T : ℝ) :
    (∀ δ, allowed c a δ → cost c m s δ ≤ T) ↔
    (∀ δ, discrete c a δ → cost c m s δ ≤ T) := by
  constructor
  · intro test δ ok
    apply test
    refine ⟨?_, (Finset.card_le_card ?_).trans ok.2⟩
    · intro i
      rcases ok.1 i with e | e <;> rw [e] <;> simp [(pos i).le]
    · intro i hi
      have inc := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ok.1 i).resolve_left inc.ne'⟩
  · intro test δ ok
    let z := fun i => if 0 < δ i then (c i).dev else 0
    have valid : discrete c a z := by
      refine ⟨?_, (Finset.card_le_card ?_).trans ok.2⟩
      · intro i
        unfold z
        split <;> simp
      · intro i hi
        have hit := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra h
        exact (pos i).ne (by simpa [z, h] using hit)
    apply le_trans _ (test z valid)
    unfold cost
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    have bound := ok.1 i
    unfold z
    split_ifs <;> grind

end
end Sweep.Events

#print axioms Sweep.Events.selection
#print axioms Sweep.Events.scan_optimal
