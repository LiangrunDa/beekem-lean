module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityReduction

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

namespace Primary

open Instant.Priority (Key First slots inspect)
open Pinned.Ancestry (audit)
open Cutoff (vote)
variable {z : Nat} {d : Target.Selectors m q} {p : Flags m}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ (a : TaggedRun P bits m q) (j : Addresses m q), FlexSays hh S a j →
    Negligible (fun z ↦ magnitude (flexEvent hh S a.C (vote m)) z 1)

section
variable (sec : WithRegistration S q reveal (taggedMenu pm pq S))
include room ok sec

theorem flex_one :
    FlexAtOne hh S m q ↔ FlexCheck hh S m q := by
  constructor
  · intro pass c j yes
    have low := pass (PolyBound.const 0) c.C.player c.C.fast c.flags c.ordered
    exact low.mono fun z ↦ (yes.rate z).ge
  intro pass r pr σ T fee p ord
  obtain ⟨j,c,ε,_,yes,small,le⟩ := flex_reduction pm pq room ok sec pr ord fee
  exact (small.add ((pass c j yes).mul_poly (loss_poly pm pq c.C.d))).mono le

theorem flex_single_iff :
    FlexSingle hh S m q ↔ FlexCheck hh S m q :=
  (flex_single pm pq room ok sec).symm.trans (flex_one pm pq room ok sec)

end

def RawCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ (a : PlainRun P bits m q) (j : Addresses m q), RawSays hh S a j →
    Negligible (fun z ↦ magnitude (rawEvent hh S a.C (vote m)) z 1)

section
variable (sec : WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ a : PlainRun P bits m q, RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include room ok sec out

theorem raw_one :
    RawAtOne hh S m q ↔ RawCheck hh S m q := by
  constructor
  · intro pass c j yes
    have low := pass (PolyBound.const 0) c.C.player c.C.fast c.flags c.ordered
    exact low.mono fun z ↦ (yes.rate z).ge
  intro pass r pr σ T fee p ord
  obtain ⟨j,c,ε,_,yes,small,le⟩ := raw_reduction pm pq room ok sec out pr ord fee
  exact (small.add ((pass c j yes).mul_poly (loss_poly pm pq c.C.d))).mono le

theorem raw_single_iff :
    RawSingle hh S m q ↔ RawCheck hh S m q :=
  (raw_single pm pq room ok sec out).symm.trans (raw_one pm pq room ok sec out)

end

end Primary

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
