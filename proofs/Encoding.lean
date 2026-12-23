import Model
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/- A framed binary encoding. In particular p, k, costs and the two denominators
   use binary naturals. There is no unary encoding of an item weight. -/
namespace Selection

open Turing.MultiTapeTM

enc_structure encHit : Prefix.Item where
  charge : encNat, gain : encNat

enc_structure encRow : Row where
  fixed : encNat, nominal : encNat, hit : encHit

enc_structure encData : Data where
  rows : (encList encRow), costDen : encNat, unitDen : encNat,
  cap : encNat, limit : encNat, negative : encBool, p : encNat, k : encNat

attribute [fun_prop] encHit_charge_polyTime encHit_gain_polyTime encHit_mk_polyTime
  encRow_fixed_polyTime encRow_nominal_polyTime encRow_hit_polyTime encRow_mk_polyTime
  encData_rows_polyTime encData_costDen_polyTime encData_unitDen_polyTime
  encData_cap_polyTime encData_limit_polyTime encData_negative_polyTime
  encData_p_polyTime encData_k_polyTime encData_mk_polyTime

theorem rows_length_le (a : Data) : a.rows.length ≤ (encData a).length :=
  (length_le_length_encList _ _).trans (encData_rows_length_le a)

end Selection
