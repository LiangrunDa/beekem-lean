module

public import Scratch.BeeKEMPPT.LendMeanBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Training (blank observed)

section Law

variable {P : Suite} {m q h n : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

private theorem event_law (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Draw P m q h → Derived.Tagged P n m q)
    (pad : Bits n) (i : Wide.Slot q) (S : Sources P Unit) (b : Bool)
    (E : Transcript (User m) → Prop) :
    (law (draws S m q h) (uniform n)).real
      {w | E (Groups.outcome hh K e f k (A w.1) i b w)} =
    (Plain.reserve S n m q h).real
      {s | E (observed hh K e f k (A (Levels.adjust (blank m q) s.1.1.1)) pad i b s)} := by
  let μ := draws S m q h
  let ν := Position.block (uniform n) (q+1)
  let cut := FlexEnd.At.cut i b
  let event := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    E (Screen.view (generate m q h hh K e) f k (A w.1 (Derived.tags w.1)) w.1
      (ReadTree.cut cut (Position.extend w.2 pad)))}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod ν) :=
    measurePreserving_fst
  have keep := (Levels.adjust_preserving (blank m q) S h).prod (MeasurePreserving.id ν)
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : {w | E (Groups.outcome hh K e f k (A w.1) i b w)} =
      Prod.map id (Position.restrict (q+1)) ⁻¹' event := by
    ext w
    have le : cut ≤ q+1 := by
      have := i.isLt
      unfold cut FlexEnd.At.cut
      split <;> omega
    have same : ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut cut w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [event, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map, id_eq, same]
    rfl
  rw [pre]
  have meas := (Set.to_countable event).measurableSet.nullMeasurableSet (μ := μ.prod ν)
  exact (read.measureReal_preimage meas).trans
    ((keep.comp (fst.comp drop)).measureReal_preimage meas).symm

end Law

variable {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Classical in
theorem axis_mean (S : Setup P bits) (m q : Nat → Nat) (z k : Nat)
    (F : Mask (m z) (q z)) (A : Family (P z) (bits z) (m z) (q z))
    (i : Wide.Slot (q z)) (E : Transcript (User (m z)) → Prop) (b : Bool) :
    axisRate F (S.fill z) (Varying.positive q z) (S.K z) (S.e z) (Notice.transform S m q z)
      k A i (S.S z) (fun _ t ↦ E t) b =
    Lottery.Retry.mean fun j : Training.Draws S m q z ↦
      if E (observation S m q z k F A i b j) then (1 : ℝ) else 0 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let actors := fun x ↦ A (funds F (Varying.positive q z) (S.fill z) x)
  exact (event_law (Varying.positive q z) (S.K z) (S.e z) (Notice.transform S m q z)
    k actors (S.pad z) i (S.S z) b E).trans (Training.side_mean S m q z fun s ↦
      E (observed (Varying.positive q z) (S.K z) (S.e z) (Notice.transform S m q z) k
        (actors (Levels.adjust (blank (m z) (q z)) s.1.1.1)) (S.pad z) i b s))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
