module

public import Proofs.BeeKEM.Security.SelectLevelsFoldVoteScore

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

def report (p : Flags m) (d : Target.Selectors m q) (j : Tokens m q) : PublicEvent m :=
  fun z k t ↦ scored d z k t ∧ Instant.Mark (Varying.positive q z) (p z) (d z).2.2.1 t (j z)

variable {j : Tokens m q}

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

def FlexSays (hh : ∀ z, 0 < h z) (S : Setup P bits) (c : TaggedRun P bits m q) (j : Tokens m q) :=
  FlexGuess hh S (first q) c.C (report c.flags c.C.d j)

theorem FlexSays.marked {c : TaggedRun P bits m q} (yes : FlexSays hh S c j) :
    FlexMarked hh S c j :=
  fun z bit ω hit ↦ yes z bit ω hit.2

def RawSays (hh : ∀ z, 0 < h z) (S : Setup P bits) (c : PlainRun P bits m q) (j : Tokens m q) :=
  RawGuess hh S (first q) c.C (report c.flags c.C.d j)

theorem RawSays.marked {c : PlainRun P bits m q} (yes : RawSays hh S c j) :
    RawMarked hh S c j :=
  fun z bit ω hit ↦ yes z bit ω hit.2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q)

theorem FlexSays.rate {c : TaggedRun P bits m q} (yes : FlexSays hh S c j) (z : Nat) :
    flexKI S hh c.C.player z 1 = magnitude (flexEvent hh S c.C (vote m)) z 1 :=
  flex_vote (s := first q) (fun z bit ω h ↦ (yes z bit ω h).1) z

include pm pq in
theorem flex_report {c : TaggedRun P bits m q} (mark : FlexMarked hh S c j) :
    ∃ a : TaggedRun P bits m q, a.flags = c.flags ∧ a.C.d = c.C.d ∧ FlexSays hh S a j ∧
      ∀ z, flexKI S hh c.C.player z 1 = magnitude (flexEvent hh S a.C (vote m)) z 1 := by
  let v := screen (blank m q) c.C.d pm pq
  have ok : Enforces c.C.d (scored c.C.d) v := keep pm pq c.C.d
  have yes : FlexSays hh S (c.restrict pq v) j := by
    intro z bit ω t h
    have ready := flex_guess (hh := hh) (S := S) pq (first q) c.C ok z bit ω h
    exact flex_wrapped pq v mark z bit ω ready.1
  refine ⟨c.restrict pq v,rfl,rfl,yes,fun z ↦ ?_⟩
  rw [← yes.rate]
  exact (flex_score c.C (first q) z).trans (flex_rate pq (first q) c.C ok z).symm

theorem RawSays.rate {c : PlainRun P bits m q} (yes : RawSays hh S c j) (z : Nat) :
    rawKI S hh c.C.player q z 1 = magnitude (rawEvent hh S c.C (vote m)) z 1 :=
  raw_vote (s := first q) (fun z bit ω h ↦ (yes z bit ω h).1) z

include pm pq in
theorem raw_report {c : PlainRun P bits m q} (mark : RawMarked hh S c j) :
    ∃ a : PlainRun P bits m q, a.flags = c.flags ∧ a.C.d = c.C.d ∧ RawSays hh S a j ∧
      ∀ z, rawKI S hh c.C.player q z 1 = magnitude (rawEvent hh S a.C (vote m)) z 1 := by
  let v := screen (blank m q) c.C.d pm pq
  have ok : Enforces c.C.d (scored c.C.d) v := keep pm pq c.C.d
  have yes : RawSays hh S (c.restrict pq v) j := by
    intro z bit ω t h
    have ready := raw_guess (hh := hh) (S := S) pq (first q) c.C ok z bit ω h
    exact raw_wrapped pq v mark z bit ω ready.1
  refine ⟨c.restrict pq v,rfl,rfl,yes,fun z ↦ ?_⟩
  rw [← yes.rate]
  exact (raw_score c.C (first q) z).trans (raw_rate pq (first q) c.C ok z).symm

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
