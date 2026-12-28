module

public import Proofs.BeeKEM.Security.DualDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Dual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n : Nat} {K : Keys P} {e : P.SK ↪ Bits n}
    {A : Game.Player Bool (Pair.Response P n)} {k q : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def draws : Measure (Draw P) :=
  (S.inputs Two.width).prod (S.inputs Two.width)

instance : IsProbabilityMeasure (draws S) := by unfold draws; infer_instance

noncomputable def source : Sources P (Extra P) where
  root := S.root
  side := S.side.prod (S.inputs Two.width)
  pairs := S.pairs
  keys := S.keys
  coins := S.coins
  root_prob := inferInstance
  side_prob := inferInstance
  pairs_prob := inferInstance
  keys_prob := inferInstance
  coins_prob := inferInstance

theorem get_preserving (u : Bool) :
    MeasurePreserving (fun x ↦ get x u) (draws S) (S.inputs Two.width) := by
  cases u
  · exact measurePreserving_fst
  · exact measurePreserving_snd

theorem split_left :
    MeasurePreserving (split false) (draws S) ((source S).inputs Two.width) := by
  let l := Measure.pi fun i ↦ S.layer (Two.width i)
  let t := S.inputs Two.width
  exact ((measurePreserving_prodAssoc S.root S.side t).prod (MeasurePreserving.id l)).comp
    (Sources.exchange (S.root.prod S.side) l t)

theorem split_preserving (u : Bool) :
    MeasurePreserving (split u) (draws S) ((source S).inputs Two.width) := by
  cases u
  · exact split_left S
  · exact (split_left S).comp Measure.measurePreserving_swap

theorem valid (v : Two.Consistent S K) : ∀ᵐ x ∂draws S, Valid K x := by
  have good (u : Bool) := (get_preserving S u).quasiMeasurePreserving.ae v.valid
  refine ((good false).and (good true)).mono fun _ h u ↦ ?_
  cases u
  · exact h.1
  · exact h.2

end Proofs.BeeKEM.Security.Live.Dual
