module

public import Proofs.BeeKEM.Security.SelectLevelsSweepPending

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {x : Amount} {F : (Nat → Nat) → Amount}

def SlowClose (q : Nat → Nat) (x : Amount) (F : (Nat → Nat) → Amount) :=
  Slowly fun R ↦ Residual.Close x (fun z k ↦ F R z (clipped q z k))

def SlowSmall (q : Nat → Nat) (F : (Nat → Nat) → Amount) :=
  Slowly fun R ↦ WindowSmall q (F R)

def OftenSmall (q : Nat → Nat) (F : (Nat → Nat) → Amount) :=
  ArbitrarilySlow fun R ↦ WindowSmall q (F R)

theorem slowClose (fixed : TailClose q x (fun b ↦ F (fun _ ↦ b)))
    (point : ∀ R z k, F R z k = F (fun _ ↦ R z) z k) : SlowClose q x F := by
  let t := fun b ↦ F (fun _ ↦ b)
  let step := fun b z k ↦ t b z k - t (b+1) z k
  obtain ⟨U,rise,ok⟩ := fixed.growth (g := step) (fun _ _ _ ↦ rfl)
  refine ⟨U,rise,fun R _ le ↦ ?_⟩
  have eq : (fun z k ↦ F R z (clipped q z k)) =
      (fun z k ↦ t (R z) z (clipped q z k)) := funext fun z ↦ funext fun _ ↦ point R z _
  change Residual.Close x (fun z k ↦ F R z (clipped q z k))
  rw [eq]
  exact ok.select (fun z _ ↦ R z) (fun z _ _ ↦ le z)

theorem SlowClose.small (ok : SlowClose q x F) (yes : UniformSmall (magnitude x)) :
    SlowSmall q F := by
  obtain ⟨U,rise,close⟩ := ok
  exact ⟨U,rise,fun R grow le ↦
    (window_iff q _).mp ((close R grow le).iff_small.mp yes)⟩

theorem SlowClose.transfer (ok : SlowClose q x F) (yes : OftenSmall q F) :
    UniformSmall (magnitude x) := by
  obtain ⟨U,rise,close⟩ := ok
  obtain ⟨R,grow,le,small⟩ := yes U rise
  exact (close R grow le).transfer ((window_iff q _).mpr small)

theorem SlowClose.iff_slow (ok : SlowClose q x F) :
    UniformSmall (magnitude x) ↔ SlowSmall q F :=
  ⟨ok.small,fun yes ↦ ok.transfer (Slowly.arbitrary yes)⟩

theorem SlowClose.iff_often (ok : SlowClose q x F) :
    UniformSmall (magnitude x) ↔ OftenSmall q F :=
  ⟨fun yes ↦ Slowly.arbitrary (ok.small yes),ok.transfer⟩

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
