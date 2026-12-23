import NearInput
import Encoding
import CslibFrontier.Computability.Complexity.Problems.SubsetSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

namespace Near
open Selection Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Exponents are list lengths or bit lengths, available in unary.
    The product of the gain numerators stays in binary. -/
private theorem data_time {α : Type} {e : α ↪ List Bool} (c : Bool) {I : α → Input}
    (hv : ComputableInPolyTime (fun a => (I a).values) e (encList encNat))
    (hp : ComputableInPolyTime (fun a => (I a).p) e encNat)
    (hb : ComputableInPolyTime (fun a => (I a).B) e encNat) :
    ComputableInPolyTime (fun a => (I a).data c) e encData := by
  have hw := binary_two_pow.comp (binary_size.comp (binary_sum.comp hv))
  have hn := binary_two_pow.comp (binary_size.comp (binary_sub' hp (const 1)))
  have hu := binary_mul' (binary_two_pow.comp (length_list' hv)) hw
  have hj := binary_mul' (binary_mul' (const 16) hn) hw
  have hd := binary_mul' hj hu
  have hoff := binary_sub' (binary_mul' (const 2) hb) (const 1)
  have hi := fst e encNat
  have hx := snd e encNat
  have hterm := binary_mul' ((binary_mul' (const 2) hp).comp hi) hx
  have hg := binary_sub' ((binary_add' (binary_mul' hp hd) hoff).comp hi) hterm
  have hr := binary_prod.comp (mapWithInput (f := fun x => (I x).g) hv hg)
  have hf := binary_mul' (binary_add' hp (const 1)) hd
  have hrows : ComputableInPolyTime (fun x => (I x).values.map (I x).row)
      e (encList encRow) := by
    have hm := binary_sub'
      (binary_add' (binary_add' (hd.comp hi) (binary_mul' (hj.comp hi) hx)) hterm) (hoff.comp hi)
    have hprice := binary_div' ((binary_mul' hr hd).comp hi) hg
    exact mapWithInput hv (encRow_mk_polyTime (hf.comp hi) hm (encHit_mk_polyTime hprice hg))
  have ht := binary_add' (binary_add' (binary_mul' (binary_mul' hp hp) hd) (binary_mul' hj hb))
    (binary_div' hj (const 2))
  have hextra : ComputableInPolyTime
      (fun x => if c then (I x).p * (I x).F else 0) e encNat := by
    cases c
    · exact const 0
    · exact binary_mul' hp hf
  exact encData_mk_polyTime hrows hd hr hr (binary_add' ht hextra)
    (const false) hp (const (if c then 1 else 0))

theorem reduction_time (c : Bool) :
    ComputableInPolyTime (fun x : SubsetSumInstance => (source x.numbers x.target).data c)
      encSubsetSum encData := by
  let vs := fun x : SubsetSumInstance =>
    if 0 < x.target then (if x.target ≤ x.numbers.sum then x.numbers else [2]) else [2]
  let t := fun x : SubsetSumInstance =>
    if 0 < x.target then (if x.target ≤ x.numbers.sum then x.target else 1) else 2
  let I := fun x : SubsetSumInstance => source x.numbers x.target
  have eq (x) : (I x).values = (vs x).map Nat.succ ++ List.replicate (vs x).length 1 ∧
      (I x).p = (vs x).length ∧ (I x).B = t x + (vs x).length := by
    unfold I source vs t
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have hv : ComputableInPolyTime vs encSubsetSum (encList encNat) := by unfold vs; fun_prop
  have ht : ComputableInPolyTime t encSubsetSum encNat := by unfold t; fun_prop
  have hlen := length_list' hv
  have hp := unary_to_binary.comp hlen
  refine data_time c (I := I) ?_ ?_ ?_
  · rw [funext fun x => (eq x).1]
    have hsucc : ComputableInPolyTime Nat.succ encNat encNat := binary_add' id' (const 1)
    exact listAppend' ((ComputableInPolyTime.map hsucc).comp hv) (replicate hlen (const 1))
  · rw [funext fun x => (eq x).2.1]
    exact hp
  · rw [funext fun x => (eq x).2.2]
    exact binary_add' ht hp

theorem test_time : ComputableInPolyTime test encData encBool := by
  unfold test
  fun_prop

end Near
