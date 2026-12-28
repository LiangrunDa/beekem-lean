module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRequestGap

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

open Survives.Position (norm)

namespace OnePolicy

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {G : Policies.Rules m q} {other : Bool}
    (ph : PolyBound h) (small : Negligible S.honestError)

def shared (B G : Policies.Rules m q) : Many.Test m q :=
  common (absent B) (absent G)

theorem shared_iff (B G : Policies.Rules m q) (i : Slot (q z)) (t : Transcript (User (m z))) :
    shared B G z k i t ↔ ∃ p : Slot (q z), Screen.Marked i.val (record p.val t) ∧
      OriginalBudget.missing B z k i (record p.val t) ∧
      OriginalBudget.missing G z k i (record p.val t) := Iff.rfl

include room ok ph small

theorem flex_shared (sec : WithRegistration S q reveal (flex pm pq B S))
    (aux : WithRegistration S q other (flex pm pq G S)) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (shared B G) r :=
  flex_common_all pm pq room ok.bits ph small
    (flex_rules pm pq room ok sec) (flex_rules pm pq room ok aux)

theorem raw_shared (sec : WithRegistration S q reveal (raw pm pq B S))
    (out : ∀ J : RawRun P bits pm pq B, RandomBits.Unary.Root S.S S.T q S.e (root pm pq B S J))
    (aux : WithRegistration S q other (raw pm pq G S))
    (extra : ∀ J : RawRun P bits pm pq G, RandomBits.Unary.Root S.S S.T q S.e (root pm pq G S J)) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (shared B G) r :=
  raw_common_all pm pq room ok.bits ph small
    (raw_rules pm pq room ok sec out) (raw_rules pm pq room ok aux extra)

end OnePolicy

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
