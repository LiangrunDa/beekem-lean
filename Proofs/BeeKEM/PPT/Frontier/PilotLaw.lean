module

public import Proofs.BeeKEM.PPT.Frontier.PilotTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Training (blank observed)

section Law

variable {P : Suite} {m q h n : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

private theorem axis_law (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (pad : Bits n) (i : Wide.Slot q) (S : Sources P Unit) (b : Bool)
    (E : Draw P m q h → Transcript (User m) → Prop) :
    Online.Adaptive.axisRate hh K e f k A i S E b =
      (Plain.reserve S n m q h).real {s | E (Levels.adjust (blank m q) s.1.1.1)
        (observed hh K e f k A pad i b s)} := by
  let μ := draws S m q h
  let ν := Position.block (uniform n) (q+1)
  let c := FlexEnd.At.cut i b
  let F := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    E w.1 (Screen.view (generate m q h hh K e) f k (A (Derived.tags w.1)) w.1
      (ReadTree.cut c (Position.extend w.2 pad)))}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod ν) :=
    measurePreserving_fst
  have keep := (Levels.adjust_preserving (blank m q) S h).prod (MeasurePreserving.id ν)
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : {w : Groups.Trial P n m q h | E w.1 (Groups.outcome hh K e f k A i b w)} =
      Prod.map id (Position.restrict (q+1)) ⁻¹' F := by
    ext w
    have le : c ≤ q+1 := by
      have := i.isLt
      unfold c FlexEnd.At.cut
      split <;> omega
    have same : ReadTree.cut c (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut c w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [F,Set.mem_ofPred_eq,Set.mem_preimage,Prod.map,id_eq,same]
    rfl
  rw [Online.Adaptive.axisRate,pre]
  have meas : NullMeasurableSet F (μ.prod ν) := (Set.to_countable F).measurableSet.nullMeasurableSet
  exact (read.measureReal_preimage meas).trans
    ((keep.comp (fst.comp drop)).measureReal_preimage meas).symm

end Law

variable {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Classical in
theorem axis_mean (S : Setup P bits) (m q : Nat → Nat) (z k : Nat)
    (A : Derived.Tagged (P z) (bits z) (m z) (q z)) (i : Wide.Slot (q z)) (bit : Bool)
    (E : Draw (P z) (m z) (q z) (Varying.height q z) → Transcript (User (m z)) → Prop) :
    Levels.Online.Adaptive.axisRate (Varying.positive q z) (S.K z) (S.e z)
      (Notice.transform S m q z) k A i (S.S z) E bit =
    Lottery.Retry.mean fun j : Training.Draws S m q z ↦
      let w := Training.side S m q z j
      if E (Levels.adjust (Training.blank (m z) (q z)) w.1.1.1)
        (Training.observed (Varying.positive q z) (S.K z) (S.e z) (Notice.transform S m q z)
          k A (S.pad z) i bit w) then (1 : ℝ) else 0 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact (axis_law (Varying.positive q z) (S.K z) (S.e z) (Notice.transform S m q z)
    k A (S.pad z) i (S.S z) bit E).trans (Training.side_mean S m q z fun w ↦
      E (Levels.adjust (blank (m z) (q z)) w.1.1.1) (observed (Varying.positive q z)
        (S.K z) (S.e z) (Notice.transform S m q z) k A (S.pad z) i bit w))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
