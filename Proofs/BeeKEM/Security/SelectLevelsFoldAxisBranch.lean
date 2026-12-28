module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAxisParts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace LocalTests

open Transfer (meet Classes)
open Transfer.Output (active Sub)
open Shape (High witness)
open Wide.Select.Meter (first_value)

variable {u v : Many.Test m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq

theorem flex_branches (bad : Transfer.FlexTarget hh S (meet u (CountTests.denied m q)))
    (good : Transfer.FlexTarget hh S (meet u (free m q))) : Transfer.FlexTarget hh S u := by
  apply (observe u).flex pq
  apply ((split pm pq).keep u).flex pq
  intro j
  exact Transfer.Output.flex_partition pq (fun z ↦ (j z).val = 0)
    ((on_conflict pm pq j).flex pq bad) ((on_free pm pq j).flex pq good)

theorem flex_bad
    (tests : ∀ j : Conflict.Choice m q, Transfer.FlexTarget hh S (meet u (Conflict.first j))) :
    Transfer.FlexTarget hh S (meet u (CountTests.denied m q)) :=
  ((Conflict.classes pm pq).keep u).flex pq tests

theorem flex_denied_iff :
    Transfer.FlexTarget hh S (Past.denied u) ↔
      ∀ j : Conflict.Choice m q, Transfer.FlexTarget hh S (meet u (Conflict.first j)) := by
  constructor
  · intro test j
    have sub : Sub (meet u (Conflict.first j)) (Past.denied u) := by
      refine ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ ⟨yes.1,?_⟩⟩
      exact (Conflict.iff_clash.mpr ⟨yes.2.1,_,yes.2.2.1⟩).2
    exact sub.flex pq test
  intro tests
  have sub : Sub (Past.denied u) (meet u (CountTests.denied m q)) :=
    ⟨0,fun _ _ _ _ _ _ _ run hit yes ↦ ⟨yes.1,Native.present_of_hit run hit,yes.2⟩⟩
  exact sub.flex pq (flex_bad pm pq tests)

theorem raw_branches (bad : Transfer.RawTarget hh S (meet u (CountTests.denied m q)))
    (good : Transfer.RawTarget hh S (meet u (free m q))) : Transfer.RawTarget hh S u := by
  apply (observe u).raw pq
  apply ((split pm pq).keep u).raw pq
  intro j
  exact Transfer.Output.raw_partition pq (fun z ↦ (j z).val = 0)
    ((on_conflict pm pq j).raw pq bad) ((on_free pm pq j).raw pq good)

theorem raw_bad
    (tests : ∀ j : Conflict.Choice m q, Transfer.RawTarget hh S (meet u (Conflict.first j))) :
    Transfer.RawTarget hh S (meet u (CountTests.denied m q)) :=
  ((Conflict.classes pm pq).keep u).raw pq tests

theorem raw_denied_iff :
    Transfer.RawTarget hh S (Past.denied u) ↔
      ∀ j : Conflict.Choice m q, Transfer.RawTarget hh S (meet u (Conflict.first j)) := by
  constructor
  · intro test j
    have sub : Sub (meet u (Conflict.first j)) (Past.denied u) := by
      refine ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ ⟨yes.1,?_⟩⟩
      exact (Conflict.iff_clash.mpr ⟨yes.2.1,_,yes.2.2.1⟩).2
    exact sub.raw pq test
  intro tests
  have sub : Sub (Past.denied u) (meet u (CountTests.denied m q)) :=
    ⟨0,fun _ _ _ _ _ _ _ run hit yes ↦ ⟨yes.1,Native.present_of_hit run hit,yes.2⟩⟩
  exact sub.raw pq (raw_bad pm pq tests)

end LocalTests

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
