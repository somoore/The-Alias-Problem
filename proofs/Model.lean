import Prefix

/- Binary integers represent two common denominators, one for costs and one
   for charges. Positivity and the reciprocal identity are checked on input. -/
namespace Selection

structure Row where
  fixed : Nat
  nominal : Nat
  hit : Prefix.Item

structure Data where
  rows : List Row
  costDen : Nat
  unitDen : Nat
  cap : Nat
  limit : Nat
  negative : Bool
  p : Nat
  k : Nat

def well (a : Data) : Prop :=
  0 < a.rows.length ∧ a.p ≤ a.rows.length ∧ a.k ≤ a.p ∧
  0 < a.costDen ∧ 0 < a.unitDen ∧ 0 < a.cap ∧
  ∀ i ∈ a.rows, i.hit.charge * i.hit.gain = a.unitDen * a.costDen

def pick (rows : List Row) (mask : List Bool) : List Row :=
  ((rows.zip mask).filter (fun p => p.2)).map Prod.fst

def both (x y : List Bool) : Nat :=
  ((x.zip y).filter (fun p => p.1 && p.2)).length

def feasible (coupled : Bool) (a : Data) (x y : List Bool) : Prop :=
  x.length = a.rows.length ∧ y.length = a.rows.length ∧
  (if coupled then
    (pick a.rows x).length = a.p ∧ (pick a.rows y).length = a.p ∧ a.p - a.k ≤ both x y
   else
    (pick a.rows x).length + (pick a.rows y).length = a.p ∧ both x y = 0)

def base (a : Data) (x y : List Bool) : Nat :=
  ((pick a.rows x).map Row.fixed).sum + ((pick a.rows y).map Row.nominal).sum

def hits (a : Data) (y : List Bool) := (pick a.rows y).map Row.hit

def passes (a : Data) (x y : List Bool) : Prop :=
  ∀ zs : List Prefix.Item, zs.Sublist (hits a y) → Prefix.price zs ≤ a.cap →
    base a x y + Prefix.reward zs ≤ a.limit

def accepts (coupled unitOnly : Bool) (a : Data) : Prop :=
  well a ∧ a.negative = false ∧ (unitOnly = true → a.cap = a.unitDen) ∧
  ∃ x y : List Bool, feasible coupled a x y ∧ passes a x y

end Selection
