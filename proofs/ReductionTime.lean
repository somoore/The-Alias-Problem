import Encoding
import Transform
import Widths
import CslibFrontier.Computability.Complexity.Problems.SubsetSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/- Weights and products stay in binary. Only the list length is needed
   in unary to count the padding entries. -/
namespace Selection

open Anchor Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem build_time {α : Type} {e : α ↪ List Bool}
    (coupled : Bool) {I : α → Instance} {q : α → Nat} (k : Nat)
    (hv : ComputableInPolyTime (fun a => (I a).values) e (encList encNat))
    (hb : ComputableInPolyTime (fun a => (I a).B) e encNat)
    (hq : ComputableInPolyTime q e encNat) :
    ComputableInPolyTime (fun a => build coupled (I a) (q a) k) e encData := by
  have hs : ComputableInPolyTime (fun a => (I a).scale) e encNat := by
    simp only [Widths.scale_eq_prod]
    exact binary_prod.comp hv
  have hw := binary_add' (binary_sum.comp hv) (const 1)
  have hd := binary_mul' hw (binary_add' hb (const 1))
  have hg := binary_sub' (binary_add' hw hb) (const 1)
  have ht := binary_mul' hs (binary_add' (binary_mul' hq hd) hb)
  have hf : ComputableInPolyTime (fun a => fee coupled (I a) (q a)) e encNat := by
    cases coupled
    · exact binary_add' ht hs
    · exact const 0
  have hfixed := binary_mul' hg hf
  have hanchor := encRow_mk_polyTime hfixed (const 0)
    (encHit_mk_polyTime hw (binary_mul' hg (binary_mul' hs (binary_add' hb (const 1)))))
  have hrows : ComputableInPolyTime
      (fun a => (I a).values.map (original (I a) (fee coupled (I a) (q a))))
      e (encList encRow) := by
    refine mapWithInput hv ?_
    have hi := fst e encNat
    have hx := snd e encNat
    have hr := binary_div' ((binary_mul' hs hd).comp hi) hx
    have hnom := binary_sub' (binary_mul' (hs.comp hi) (binary_add' (hd.comp hi) hx)) hr
    exact encRow_mk_polyTime (hfixed.comp hi) (binary_mul' (hg.comp hi) hnom)
      (encHit_mk_polyTime hx (binary_mul' (hg.comp hi) hr))
  exact encData_mk_polyTime (cons' hanchor hrows) (binary_mul' hs hd) hg hg
    (binary_mul' hg ht) (const false) (binary_add' hq (const 1)) (const k)

/-- Both reductions, including the fixed yes-instance for a zero target. -/
theorem reduction_time (coupled : Bool) :
    ComputableInPolyTime (fun x : SubsetSumInstance => transform coupled x.numbers x.target)
      encSubsetSum encData := by
  let vs := fun x : SubsetSumInstance => if 0 < x.target then x.numbers else [1]
  let t := fun x : SubsetSumInstance => if 0 < x.target then x.target else 1
  have pos (x) : 0 < t x := by unfold t; split <;> omega
  have eq : (fun x : SubsetSumInstance => transform coupled x.numbers x.target) =
      fun x => build coupled (padded (vs x) (t x) (pos x)) (vs x).length
        (if coupled then 1 else 0) := by
    funext x
    by_cases h : 0 < x.target <;> simp [transform, vs, t, h]
  rw [eq]
  have hv : ComputableInPolyTime vs encSubsetSum (encList encNat) := by unfold vs; fun_prop
  have ht : ComputableInPolyTime t encSubsetSum encNat := by unfold t; fun_prop
  have hlen := length_list' hv
  have hq := unary_to_binary.comp hlen
  have hsucc : ComputableInPolyTime Nat.succ encNat encNat := binary_add' id' (const 1)
  exact build_time coupled (I := fun x => padded (vs x) (t x) (pos x)) _
    (listAppend' ((ComputableInPolyTime.map hsucc).comp hv) (replicate hlen (const 1)))
    (binary_add' ht hq) hq

end Selection
