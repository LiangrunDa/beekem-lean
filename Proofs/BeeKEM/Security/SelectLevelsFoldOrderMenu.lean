module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderBook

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem at_one {f g u : Amount}
    (close : Residual.Close f (fun z k ↦ g z (clipped q z k) + u z (clipped q z k)))
    (zero : ∀ z, u z 1 = 0) :
    Residual.Close (fun z _ ↦ f z 1) (fun z _ ↦ g z 1) := by
  unfold Residual.Close at close
  obtain ⟨ε,small,le⟩ := close
  refine ⟨ε,small,fun z _ _ ↦ ?_⟩
  have eq : clipped q z 1 = 1 := min_eq_left (by omega)
  simpa only [magnitude,eq,zero,add_zero] using le z 1 le_rfl

theorem one_iff {f g : Amount}
    (close : Residual.Close (fun z _ ↦ f z 1) (fun z _ ↦ g z 1)) :
    Negligible (fun z ↦ magnitude f z 1) ↔ Negligible (fun z ↦ magnitude g z 1) :=
  ⟨fun h ↦ (close.iff_small.mp ⟨_,h,fun _ _ _ ↦ le_rfl⟩).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl),
   fun h ↦ (close.iff_small.mpr ⟨_,h,fun _ _ _ ↦ le_rfl⟩).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)⟩

structure TaggedRun (P : Nat → Suite) (bits m q : Nat → Nat) where
  flags : Flags m
  C : FlexCase P bits m q
  ordered : Flex flags C.player

structure PlainRun (P : Nat → Suite) (bits m q : Nat → Nat) where
  flags : Flags m
  C : RawCase P bits m q
  ordered : Raw flags q C.player

variable (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)

def taggedMenu (x : TaggedRun P bits m q) :=
  (Reads.book pm pq x.flags).flex (Spot.always m q) pm pq S x.C

def plainMenu (x : PlainRun P bits m q) :=
  (Reads.book pm pq x.flags).raw (Spot.always m q) pm pq S x.C

def plainRoot (x : PlainRun P bits m q) :=
  (Reads.book pm pq x.flags).root (Spot.always m q) pm pq S x.C

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
