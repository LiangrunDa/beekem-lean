module

public import Proofs.BeeKEM.Security.FixedUpdate

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open MeasureTheory IdealSecret

variable {P : Suite} {W Ω : Type} {n h q : Nat} {width : Fin h → Nat}

abbrev Side (W : Type) (n q : Nat) := W × Position.Prefix (Bits n) q

def attach (y : Input P W width) (t : Position.Prefix (Bits n) q) :
    Input P (Side W n q) width :=
  ((y.1.1, y.1.2, t), y.2)

def lift (f : Ω → Input P W width) (a : (Ω × Position.Prefix (Bits n) q) × Bits n) :
    Input P (Side W n q) width × Bits n := (attach (f a.1.1) a.1.2, a.2)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

namespace Sources

variable (S : Sources P W)

noncomputable def withPrefix (n q : Nat) : Sources P (Side W n q) where
  root := S.root
  side := S.side.prod (Position.block (uniform n) q)
  pairs := S.pairs
  keys := S.keys
  coins := S.coins
  root_prob := inferInstance
  side_prob := inferInstance
  pairs_prob := inferInstance
  keys_prob := inferInstance
  coins_prob := inferInstance

theorem attach_preserving (width : Fin h → Nat) (n q : Nat) :
    MeasurePreserving (fun z : Input P W width × Position.Prefix (Bits n) q ↦ attach z.1 z.2)
      ((S.inputs width).prod (Position.block (uniform n) q)) ((S.withPrefix n q).inputs width) := by
  let l := Measure.pi fun i ↦ S.layer (width i)
  let t := Position.block (uniform n) q
  exact ((measurePreserving_prodAssoc S.root S.side t).prod (MeasurePreserving.id l)).comp
    (exchange (S.root.prod S.side) l t)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Input P W width}

theorem lift_preserving (n q : Nat) (mp : MeasurePreserving f μ (S.inputs width)) :
    MeasurePreserving (lift f) (Position.finiteLaw μ (uniform n) q)
      (((S.withPrefix n q).inputs width).prod (uniform n)) :=
  ((S.attach_preserving width n q).comp
      (mp.prod (MeasurePreserving.id (Position.block (uniform n) q)))).prod
    (MeasurePreserving.id (uniform n))

end Sources
end Proofs.BeeKEM.Security.Batch.Path
