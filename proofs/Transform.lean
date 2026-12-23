import Model
import Anchor

namespace Selection

open Anchor

def fee (coupled : Bool) (I : Instance) (q : Nat) : Nat :=
  if coupled then 0 else I.fixed q

def original (I : Instance) (f x : Nat) : Row :=
  ⟨I.G * f, I.G * (I.scale * (I.D + x) - I.rise x), ⟨x, I.G * I.rise x⟩⟩

def anchorRow (I : Instance) (f : Nat) : Row :=
  ⟨I.G * f, 0, ⟨I.W, I.G * I.extra⟩⟩

def build (coupled : Bool) (I : Instance) (q k : Nat) : Data :=
  let f := fee coupled I q
  ⟨anchorRow I f :: I.values.map (original I f), I.scale * I.D, I.G, I.G,
    I.G * I.threshold q, false, q + 1, k⟩

/-- Zero is always attainable, including on an empty input. -/
def transform (coupled : Bool) (vs : List Nat) (t : Nat) : Data :=
  let k := if coupled then 1 else 0
  if ht : 0 < t then build coupled (padded vs t ht) vs.length k
  else build coupled (padded [1] 1 (by decide)) 1 k

end Selection
