module

public import Proofs.BeeKEM.Security.SelectLevelsFoldVoteReport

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {G : Flags m → Prop}

def FlexReports (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) (G : Flags m → Prop) :=
  ∀ (c : TaggedRun P bits m q) (j : Tokens m q), G c.flags → FlexSays hh S c j →
    Negligible (fun z ↦ magnitude (flexEvent hh S c.C (vote m)) z 1)

include pm pq in
theorem flex_restricted :
    Restricted.FlexSingle hh S m q G ↔ FlexReports hh S m q G := by
  constructor
  · intro pass c j ok yes
    have low := pass ⟨c,ok⟩ j yes.marked
    exact low.mono fun z ↦ (yes.rate z).ge
  intro pass c j mark
  obtain ⟨X,eq,_,yes,same⟩ := flex_report pm pq mark
  exact (pass X j (eq.symm ▸ c.property) yes).mono fun z ↦ (same z).le

include pm pq in
theorem flex_reports :
    FlexSingle hh S m q ↔ FlexReports hh S m q (fun _ ↦ True) := by
  rw [← flex_restricted pm pq]
  exact ⟨fun h a ↦ h a.val,fun h a ↦ h ⟨a,True.intro⟩⟩

def RawReports (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) (G : Flags m → Prop) :=
  ∀ (c : PlainRun P bits m q) (j : Tokens m q), G c.flags → RawSays hh S c j →
    Negligible (fun z ↦ magnitude (rawEvent hh S c.C (vote m)) z 1)

include pm pq in
theorem raw_restricted :
    Restricted.RawSingle hh S m q G ↔ RawReports hh S m q G := by
  constructor
  · intro pass c j ok yes
    have low := pass ⟨c,ok⟩ j yes.marked
    exact low.mono fun z ↦ (yes.rate z).ge
  intro pass c j mark
  obtain ⟨X,eq,_,yes,same⟩ := raw_report pm pq mark
  exact (pass X j (eq.symm ▸ c.property) yes).mono fun z ↦ (same z).le

include pm pq in
theorem raw_reports :
    RawSingle hh S m q ↔ RawReports hh S m q (fun _ ↦ True) := by
  rw [← raw_restricted pm pq]
  exact ⟨fun h a ↦ h a.val,fun h a ↦ h ⟨a,True.intro⟩⟩

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
