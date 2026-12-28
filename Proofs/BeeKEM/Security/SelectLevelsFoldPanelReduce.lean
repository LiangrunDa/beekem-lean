module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelError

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
variable {I : Type}

namespace Panel

open Adaptive (Encoder)
open Adaptive.CommonBits (BitsAt Pattern)
open PartialCover (Directory)

variable {N w b d : Nat} {Y : I → Pair M} {a : Transcript (User M) → Prop}
    {C : Fin w → Encoder M Q N} {t : Transcript (User M)} {i : Slot Q}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

variable (exactRows : ∀ z k, Exact (bits z) (Z z k) (W z k) (g z k))
    (add : ∀ z k, Additive (g z k)) (run : Realized q Z)
    (cards : ∀ z, 0 < Fintype.card (J z))

def total (g : Score m) : Amount :=
  fun z k ↦ g z k (Game.Accept k true)

theorem adjust (pl : PolyBound L) (D : Plans m q L) (ok : Uniform g q) :
    WindowSmall q (fun z k ↦ total g z k - balance g D z k) := by
  obtain ⟨R,grow,ε,sm,cmp⟩ := ok
  obtain ⟨N,le⟩ := Groups.bounded (q := q) (L := fun z _ ↦ L z) grow pl
    (fun _ _ _ _ ↦ le_rfl)
  refine Groups.eventually_small sm ⟨max 1 N,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨lo,late⟩ := max_le_iff.mp hz
  exact single (cmp z k pos cap) (Nat.one_le_pow _ _ lo) ((D z k).pad (le z late k pos cap))

include exactRows add run cards

theorem close (low : Approx q Z) (ok : Uniform g q) :
    Residual.Close (fun z k ↦ total g z (clipped q z k))
      (fun z k ↦ loss g q z (clipped q z k)) := by
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨L,pl,D,few⟩ := low a
  refine ⟨_,_,Few.control exactRows add run cards few,
    (window_iff q _).mpr (adjust pl D ok),?_⟩
  intro z k _
  exact Typical.Balance.Coverage.compare
    (x := total g z (clipped q z k)) (y := balance g D z (clipped q z k))
    (w := loss g q z (clipped q z k)) le_rfl le_rfl

theorem reduce (pm : PolyBound m) (pq : PolyBound q) (low : Sparse q Z) (ok : Uniform g q) :
    WindowSmall q (total g) ↔ WindowSmall q (loss g q) := by
  have pass := (sparse_iff pm pq run (fun z k ↦ (exactRows z k).covered)).mp low
  rw [← window_iff,← window_iff]
  exact (close exactRows add run cards pass ok).iff_small

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
