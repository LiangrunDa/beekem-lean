module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticInviteGroup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

namespace Broadcasts

open Wide.Select.Meter (Actor)
open Growing.RepeatedRecovery
open Pack.Syntax (BatchCase)
open Traffic.Bands.Mirror.Example
open Traffic.Bands.Mirror.Example.Meter (Setup Direct Announced rawCode flexCode)

namespace Invitations

open Live.Growing
open Broadcast.CommonRound
open Pack (throughRow Serial issued)

open Traffic.Bands.Mirror.Example.Meter (Within)
open Lottery (RawPolicy FlexPolicy)

variable {P : Nat → Suite} {bits m q h N unit u : Nat → Nat}

def rules (bits m q N : Nat → Nat) :
    Shard.Rules bits m q N (fun z ↦ m z+1) (fun _ ↦ 2) :=
  fun z _ _ ↦ groupRule (m z) (q z)

def grouped (bits m q N : Nat → Nat) : Shard.Meter.Programs (rules bits m q N) :=
  fun z _ _ ↦ ⟨⟨code (m z) (q z),fun t ↦ ⟨creator t,4⟩,fun _ ↦ rfl⟩,3⟩

theorem price (bits m q N : Nat → Nat) (pq : PolyBound q) :
    Shard.Meter.Ready (grouped bits m q N) := by
  refine ⟨_,((PolyBound.const 6).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 14),?_⟩
  intro z _ _ _
  exact ⟨(show 3 ≤ 14 by decide).trans (Nat.le_add_left _ _),within _ _,fun _ _ _ ↦
    (show 4 ≤ 14 by decide).trans (Nat.le_add_left _ _)⟩

variable {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

theorem raw_full (X : Direct P bits m)
    (room : ∀ z, Traffic.Bands.Mirror.Example.budget (X z).batch ≤ q z) :
    Shard.Full J hh K e f (fun z _ ↦ Actor.originals q (rawCode X) z) (rules bits m q N) 0 := by
  intro z k _ a
  apply buckets
  rintro _ ⟨win,draw,bit,rfl⟩
  exact staged (room z) (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) k
    (J z) a bit draw win

theorem flex_full (X : Announced P bits m q)
    (room : ∀ z tags, Traffic.Bands.Mirror.Example.budget (X z tags).value.batch ≤ q z) :
    Shard.Full J hh K e f (Actor.tagged (flexCode X)) (rules bits m q N) 0 := by
  intro z k _ a
  apply buckets
  rintro _ ⟨win,draw,bit,rfl⟩
  exact staged (room z (Derived.tags draw.1)) (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (f z) k (J z) a bit draw win

def DirectCost (X : Direct P bits m) (q u : Nat → Nat) :=
  ∀ z, Traffic.Bands.Mirror.Example.budget (X z).batch ≤ q z ∧ Within (X z).decide (q z) (u z)

def AnnouncedCost (X : Announced P bits m q) (u : Nat → Nat) :=
  ∀ z tags, (X z tags).steps ≤ u z ∧
    Traffic.Bands.Mirror.Example.budget (X z tags).value.batch ≤ q z ∧
    Within (X z tags).value.decide (q z) (u z)

variable (A : Sampling.Setup P bits) (pu : PolyBound unit)

theorem allow_raw (X : Direct P bits m) (cheap : PolyBound u) (cost : DirectCost X q u) :
    RawPolicy.Allowed (rawPolicy A pu m q) q (rawCode X) :=
  ⟨⟨X,fun z ↦ (cost z).1,rfl⟩,_,cheap.add (PolyBound.const 9),fun z ↦
    Traffic.Bands.Mirror.Example.Meter.fast _ _ (cost z).2⟩

theorem allow_flex (X : Announced P bits m q) (cheap : PolyBound u) (cost : AnnouncedCost X u) :
    FlexPolicy.Allowed (policy A pu m q) (flexCode X) :=
  ⟨⟨X,fun z tags ↦ (cost z tags).2.1,rfl⟩,_,cheap.add (PolyBound.const 9),fun z tags ↦
    ⟨Nat.add_le_add (cost z tags).1 (by decide),
      Traffic.Bands.Mirror.Example.Meter.fast _ _ (cost z tags).2.2⟩⟩

end Invitations

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
