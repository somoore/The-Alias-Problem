import Mathlib.Data.Nat.Size
import Model
import Anchor

/- The second construction uses a common cost denominator D = 2A. The
   charge denominator R need not be a power of two. No rounding is used. -/
namespace Near

open Selection

structure Input where
  values : List Nat
  p : Nat
  B : Nat
  positive : ∀ v ∈ values, 0 < v
  count : values.length = 2 * p
  hp : 0 < p
  target : 0 < B
  bounded : B ≤ values.sum

namespace Input
variable (I : Input)

def n := I.values.length
def W := 2 ^ I.values.sum.size
def N := 2 ^ (I.p - 1).size
def U := 2 ^ I.n * I.W
def J := 16 * I.N * I.W
def D := I.J * I.U
def g (v : Nat) := I.p * I.D + (2 * I.B - 1) - 2 * I.p * v
def m (v : Nat) := I.D + I.J * v + 2 * I.p * v - (2 * I.B - 1)
def R := (I.values.map I.g).prod
def price (v : Nat) := I.R * I.D / I.g v
def F := (I.p + 1) * I.D
def T := I.p * I.p * I.D + I.J * I.B + I.J / 2
def item (v : Nat) : Prefix.Item := ⟨I.price v, I.g v⟩
def row (v : Nat) : Row := ⟨I.F, I.m v, I.item v⟩
def data (c : Bool) : Data :=
  ⟨I.values.map I.row, I.D, I.R, I.R, I.T + (if c then I.p * I.F else 0),
    false, I.p, if c then 1 else 0⟩

end Input
end Near
