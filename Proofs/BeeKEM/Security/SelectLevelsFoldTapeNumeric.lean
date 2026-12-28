module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapeBound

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type} [Fintype I]

variable {J : Nat → Type} [∀ z, Fintype (J z)]
    {Z : ∀ z, Nat → J z → Pair (m z)} {W : Attention.Law m}

def Check (Z : ∀ z, Nat → J z → Pair (m z)) (D : Plans m q L) : Prop :=
  Tally.FiniteBalance q fun z k ↦ mark (Z z k) (rest D z k)

theorem check_iff (H : ∀ z k, Exact (bits z) (Z z k) (W z k) (g z k))
    (cards : ∀ z, 0 < Fintype.card (J z)) (D : Plans m q L) :
    WindowSmall q (fun z k ↦ g z k (rest D z k)) ↔ Check Z D := by
  rw [← window_iff,UniformSmall.iff_accuracy]
  constructor
  · intro d a
    obtain ⟨l,le⟩ := d a
    refine ⟨l,fun z hz k pos cap ↦ ?_⟩
    apply (Tally.numeric _ (cards z) z a).mp
    have b := le z hz k pos
    have eq : clipped q z k = k := min_eq_left cap
    simpa only [magnitude,eq,(H z k).signed] using b
  intro d a
  obtain ⟨l,le⟩ := d a
  refine ⟨l,fun z hz k pos ↦ ?_⟩
  have b := (Tally.numeric _ (cards z) z a).mpr
    (le z hz _ (clipped_pos q z pos) (clipped_le q z k))
  simpa only [magnitude,(H z (clipped q z k)).signed] using b

theorem criterion (H : ∀ z k, Exact (bits z) (Z z k) (W z k) (g z k))
    (cards : ∀ z, 0 < Fintype.card (J z)) (pl : PolyBound L)
    (pos : ∀ z, 1 ≤ L z) (ok : Uniform g q) :
    WindowSmall q (fun z k ↦ g z k (Game.Accept k true)) ↔
      ∃ D : Plans m q L, Optimal W g D ∧ Check Z D := by
  constructor
  · intro low
    obtain ⟨D,best⟩ := optimal H pos
    exact ⟨D,best,(check_iff H cards D).mp ((shift pl D ok).mp low)⟩
  rintro ⟨D,_,satisfies⟩
  exact (shift pl D ok).mpr ((check_iff H cards D).mpr satisfies)

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
