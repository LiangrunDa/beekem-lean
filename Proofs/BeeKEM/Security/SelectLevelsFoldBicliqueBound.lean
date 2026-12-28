module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueAssign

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

namespace PairCount

variable [Fintype I] (D : Assignment Y p k C l)

noncomputable def pairs := (Biclique.edges (needs D) (forbids D)).card

noncomputable def misses (Y : I → Pair M) (p : 0 < u) (k : Nat)
    (B : Plan M Q c) (b : Bool) :=
  yes (mark Y (extra B p k) b)

theorem mem_misses {B : Plan M Q c} {b : Bool} {j : I} :
    j ∈ misses Y p k B b ↔ extra B p k (Y j b) := by
  simp only [misses,yes,mem_filter,mem_univ,true_and,marked]

theorem forward (run : ∀ x, Replay.RealLog Q p k (traceAt Y x))
    (fast : ∀ j, (C j).Within d) :
    ∃ B : Plan M Q (budget M Q N w l d),
      ∀ b, (misses Y p k B b).card^2 ≤ l*(N+1)*pairs D := by
  obtain ⟨T,small⟩ := Biclique.select (needs D) (forbids D)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at small
  refine ⟨make C (row T) fast,fun b ↦ le_trans (Nat.pow_le_pow_left ?_ 2) small⟩
  apply card_le_card_of_injOn (fun i ↦ (i,b))
  · intro i hi
    exact (Biclique.fail_iff ..).mpr fun ok ↦
      retained D (run (i,b)) fast ok (mem_misses.mp hi)
  exact fun _ _ _ _ eq ↦ (Prod.mk.inj eq).1

theorem tiny {a : Nat} (run : ∀ x, Replay.RealLog Q p k (traceAt Y x))
    (fast : ∀ j, (C j).Within d) (low : a^2 * (l*(N+1)*pairs D) ≤ Fintype.card I ^ 2) :
    ∃ B : Plan M Q (budget M Q N w l d),
      ∀ b, a * (misses Y p k B b).card ≤ Fintype.card I := by
  obtain ⟨B,le⟩ := forward D run fast
  refine ⟨B,fun b ↦ (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (le b)).trans low

end PairCount

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
