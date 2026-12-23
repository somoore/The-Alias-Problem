import Encoding
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/- A witness consists of two bit masks. Checking the adversary uses all
   affordable prefixes of the selected deviations, sorted by decreasing gain. -/
namespace Selection

open Prefix

def sortedHits (xs : List Item) := xs.mergeSort (fun a b => decide (b.gain ≤ a.gain))

def checkHits (xs : List Item) (cap base threshold : Nat) : Bool :=
  (List.range (xs.length + 1)).all fun n =>
    !(decide (price ((sortedHits xs).take n) ≤ cap)) ||
      decide (base + reward ((sortedHits xs).take n) ≤ threshold)

theorem checkHits_iff {xs : List Item} {prod : Nat} (pos : 0 < prod)
    (recip : ∀ i ∈ xs, i.charge * i.gain = prod) (cap base threshold : Nat) :
    checkHits xs cap base threshold = true ↔
      ∀ ys : List Item, ys.Sublist xs → price ys ≤ cap → base + reward ys ≤ threshold := by
  have perm : (sortedHits xs).Perm xs := List.mergeSort_perm xs _
  have sorted : (sortedHits xs).Pairwise (fun i j => i.gain ≥ j.gain) :=
    (List.pairwise_mergeSort (le := fun a b : Item => decide (b.gain ≤ a.gain))
      (by simp; omega) (by simp; omega) xs).imp (by simp)
  simp only [checkHits, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro checks
    apply (certificate_iff pos recip cap base threshold).mpr
    obtain ⟨kept, rest, eq, fit, full⟩ := Prefix.split pos _
      (fun i hi => recip i (perm.mem_iff.mp hi)) sorted cap
    have len := perm.length_eq
    rw [eq] at sorted len perm
    refine ⟨kept, rest, ⟨perm, sorted, fit, full⟩, ?_⟩
    rw [List.length_append] at len
    have guard := checks kept.length (by omega)
    rw [eq, List.take_left] at guard
    exact guard.resolve_left (fun bad => bad fit)
  · intro bound n _
    obtain ⟨zs, eq, sub⟩ := List.exists_perm_sublist (List.take_sublist n _) perm
    unfold price reward at *
    rw [← (eq.map Item.charge).sum_nat, ← (eq.map Item.gain).sum_nat]
    by_cases ok : (zs.map Item.charge).sum ≤ cap
    · exact Or.inr (bound zs sub ok)
    · exact Or.inl ok


def checkData (unitOnly : Bool) (a : Data) : Bool :=
  decide (0 < a.rows.length) && decide (a.p ≤ a.rows.length) && decide (a.k ≤ a.p) &&
    decide (0 < a.costDen) && decide (0 < a.unitDen) && decide (0 < a.cap) &&
    (a.rows.all fun i => decide (i.hit.charge * i.hit.gain = a.unitDen * a.costDen)) &&
    (!a.negative) && ((!unitOnly) || decide (a.cap = a.unitDen))

theorem checkData_iff (unitOnly : Bool) (a : Data) :
    checkData unitOnly a = true ↔
      well a ∧ a.negative = false ∧ (unitOnly = true → a.cap = a.unitDen) := by
  cases unitOnly <;> simp [checkData, well, and_assoc]

def checkPlan (coupled : Bool) (a : Data) (x y : List Bool) : Bool :=
  decide (x.length = a.rows.length) && decide (y.length = a.rows.length) &&
    (if coupled then
      decide ((pick a.rows x).length = a.p) && decide ((pick a.rows y).length = a.p) &&
      decide (a.p - a.k ≤ both x y)
    else
      decide ((pick a.rows x).length + (pick a.rows y).length = a.p) && decide (both x y = 0))

theorem checkPlan_iff (coupled : Bool) (a : Data) (x y : List Bool) :
    checkPlan coupled a x y = true ↔ feasible coupled a x y := by
  cases coupled <;> simp [checkPlan, feasible, and_assoc]

/-- The witness is two bit masks in row order. The length check in
    checkPlan rejects any truncated mask or surplus bits. -/
def verifier (coupled unitOnly : Bool) (w : Data × List Bool) : Bool :=
  let a := w.1
  let x := w.2.take a.rows.length
  let y := w.2.drop a.rows.length
  checkData unitOnly a && checkPlan coupled a x y &&
    checkHits (hits a y) a.cap (base a x y) a.limit

theorem checkPasses_iff {a : Data} (hw : well a) (x y : List Bool) :
    checkHits (hits a y) a.cap (base a x y) a.limit = true ↔ passes a x y := by
  obtain ⟨_, _, _, hc, hu, _, hall⟩ := hw
  apply checkHits_iff (Nat.mul_pos hu hc)
  intro i hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  obtain ⟨⟨r', b⟩, hr', rfl⟩ := List.mem_map.mp hr
  exact hall r' (List.of_mem_zip (List.mem_filter.mp hr').1).1

theorem verifier_sound {coupled unitOnly : Bool} (a : Data) (w : List Bool)
    (h : verifier coupled unitOnly (a, w) = true) : accepts coupled unitOnly a := by
  simp only [verifier, Bool.and_eq_true, checkData_iff, checkPlan_iff] at h
  obtain ⟨⟨⟨hw, sign, unit⟩, plan⟩, ok⟩ := h
  exact ⟨hw, sign, unit, _, _, plan, (checkPasses_iff hw _ _).mp ok⟩

theorem verifier_complete {coupled unitOnly : Bool} {a : Data} (h : accepts coupled unitOnly a) :
    ∃ w, verifier coupled unitOnly (a, w) = true ∧ w.length = 2 * a.rows.length := by
  obtain ⟨hw, sign, unit, x, y, plan, ok⟩ := h
  refine ⟨x ++ y, ?_, by rw [List.length_append, plan.1, plan.2.1, Nat.two_mul]⟩
  simp only [verifier, Bool.and_eq_true, checkData_iff, checkPlan_iff]
  rw [← plan.1, List.take_left, List.drop_left]
  exact ⟨⟨⟨hw, sign, unit⟩, plan⟩, (checkPasses_iff hw _ _).mpr ok⟩

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {γ : Type} {e : γ ↪ List Bool}

private theorem sort_time {xs : γ → List Item} (hxs : ComputableInPolyTime xs e (encList encHit)) :
    ComputableInPolyTime (fun w => sortedHits (xs w)) e (encList encHit) := by
  apply mergeSortWithInput (r := fun _ a b => b.gain ≤ a.gain) hxs
  · fun_prop
  · intros; omega
  · intros; omega

private theorem checkHits_time {xs : γ → List Item} {cap b lim : γ → Nat}
    (hxs : ComputableInPolyTime xs e (encList encHit))
    (hc : ComputableInPolyTime cap e encNat) (hb : ComputableInPolyTime b e encNat)
    (hl : ComputableInPolyTime lim e encNat) :
    ComputableInPolyTime (fun w => checkHits (xs w) (cap w) (b w) (lim w)) e encBool := by
  unfold checkHits
  refine allWithInput (range.comp (unary_add' (length_list' hxs) (const 1))) ?_
  have hi := fst e encUnary
  have ht := listTakeWithInput ((sort_time hxs).comp hi) (snd e encUnary)
  have hp := binary_sum.comp ((ComputableInPolyTime.map (encHit_charge_polyTime id')).comp ht)
  have hr := binary_sum.comp ((ComputableInPolyTime.map (encHit_gain_polyTime id')).comp ht)
  exact bool_or' (bool_not.comp (binary_le' hp (hc.comp hi)))
    (binary_le' (binary_add' (hb.comp hi) hr) (hl.comp hi))

private theorem checkData_time (unitOnly : Bool) :
    ComputableInPolyTime (checkData unitOnly) encData encBool := by
  have hl := unary_to_binary.comp (length_list' (encData_rows_polyTime id'))
  have hp := encData_p_polyTime id'
  have hk := encData_k_polyTime id'
  have hc := encData_costDen_polyTime id'
  have hu := encData_unitDen_polyTime id'
  have hb := encData_cap_polyTime id'
  have hh := encRow_hit_polyTime (snd encData encRow)
  have hall := allWithInput (test := fun a i => decide
      (i.hit.charge * i.hit.gain = a.unitDen * a.costDen)) (encData_rows_polyTime id')
    (decide_eq' (binary_mul' (encHit_charge_polyTime hh) (encHit_gain_polyTime hh))
      ((binary_mul' hu hc).comp (fst encData encRow)))
  have hlen := bool_and' (binary_lt' (const 0) hl) (binary_le' hp hl)
  have hpos := bool_and' (bool_and' (bool_and' (bool_and' hlen (binary_le' hk hp))
    (binary_lt' (const 0) hc)) (binary_lt' (const 0) hu)) (binary_lt' (const 0) hb)
  exact bool_and' (bool_and' (bool_and' hpos hall) (bool_not.comp (encData_negative_polyTime id')))
    (bool_or' (const (!unitOnly)) (decide_eq' hb hu))

private theorem pick_time {rs : γ → List Row} {x : γ → List Bool}
    (hrs : ComputableInPolyTime rs e (encList encRow))
    (hx : ComputableInPolyTime x e (encList encBool)) :
    ComputableInPolyTime (fun w => pick (rs w) (x w)) e (encList encRow) := by
  have hz := (zip encRow encBool).comp (hrs.prod hx)
  exact (ComputableInPolyTime.map (fst encRow encBool)).comp
    ((filter (snd encRow encBool)).comp hz)

private theorem both_time {x y : γ → List Bool}
    (hx : ComputableInPolyTime x e (encList encBool))
    (hy : ComputableInPolyTime y e (encList encBool)) :
    ComputableInPolyTime (fun w => both (x w) (y w)) e encNat := by
  have hz := (zip encBool encBool).comp (hx.prod hy)
  have htest := bool_and' (fst encBool encBool) (snd encBool encBool)
  exact unary_to_binary.comp (length_list' ((filter htest).comp hz))

private theorem checkPlan_time (coupled : Bool) {a : γ → Data} {x y : γ → List Bool}
    (ha : ComputableInPolyTime a e encData)
    (hx : ComputableInPolyTime x e (encList encBool))
    (hy : ComputableInPolyTime y e (encList encBool)) :
    ComputableInPolyTime (fun w => checkPlan coupled (a w) (x w) (y w)) e encBool := by
  have hr := encData_rows_polyTime ha
  have hlen := bool_and' (decide_eq' (length_list' hx) (length_list' hr))
    (decide_eq' (length_list' hy) (length_list' hr))
  have hx' := unary_to_binary.comp (length_list' (pick_time hr hx))
  have hy' := unary_to_binary.comp (length_list' (pick_time hr hy))
  have hp := encData_p_polyTime ha
  cases coupled
  · exact bool_and' hlen (bool_and' (decide_eq' (binary_add' hx' hy') hp)
      (decide_eq' (both_time hx hy) (const 0)))
  · exact bool_and' hlen (bool_and' (bool_and' (decide_eq' hx' hp) (decide_eq' hy' hp))
      (binary_le' (binary_sub' hp (encData_k_polyTime ha)) (both_time hx hy)))

theorem verifier_time (coupled unitOnly : Bool) :
    ComputableInPolyTime (verifier coupled unitOnly) (encProd encData encBits) encBool := by
  have ha := fst encData encBits
  have hw := snd encData encBits
  have hr := encData_rows_polyTime ha
  have hx := bitsToList.comp (bitsTakeWithInput hw (length_list' hr))
  have hy := bitsToList.comp (bitsDropWithInput hw (length_list' hr))
  have hpx := pick_time hr hx
  have hpy := pick_time hr hy
  have hh := (ComputableInPolyTime.map (encRow_hit_polyTime id')).comp hpy
  have hf := binary_sum.comp ((ComputableInPolyTime.map (encRow_fixed_polyTime id')).comp hpx)
  have hn := binary_sum.comp ((ComputableInPolyTime.map (encRow_nominal_polyTime id')).comp hpy)
  exact bool_and' (bool_and' ((checkData_time unitOnly).comp ha) (checkPlan_time coupled ha hx hy))
    (checkHits_time hh (encData_cap_polyTime ha) (binary_add' hf hn) (encData_limit_polyTime ha))

theorem mem_np (coupled unitOnly : Bool) :
    {a | accepts coupled unitOnly a} ∈ NP encData := by
  refine mem_NP_of_check (p := 2 * Polynomial.X)
    Decoder.bits (verifier_time coupled unitOnly) verifier_sound ?_
  intro a h
  obtain ⟨w, check, len⟩ := verifier_complete h
  refine ⟨w, check, ?_⟩
  change w.length ≤ _
  rw [len, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  exact Nat.mul_le_mul_left _ (rows_length_le a)

end Selection
