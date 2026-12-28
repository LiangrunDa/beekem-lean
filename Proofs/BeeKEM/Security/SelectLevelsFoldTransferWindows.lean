module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferBit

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

namespace Multiple

open OperationTrace.Multiple (All)
open Phase.Private.Window
variable {D : Library m q} {t : Transcript (User (m z))}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

variable {u : Many.Test m q} (pr : PolyBound r)
include room ok pr

theorem flex_iff (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) (D : Library m q)
    (fast : FlexFast T) :
    UniformSmall (flexKI S hh T) ↔ WindowSmall q (Many.flexGap hh S T (missed D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have same := flex_close (hh := hh) pm pq room ok sec D pr fast
  rw [Phase.Private.flex_eq,same.iff_small,window_iff]

theorem flex_windows (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) (cover : Includes D u)
    (fast : FlexFast T) :
    ∃ (w : Schedule q) (ε : Nat → ℝ≥0∞), Negligible ε ∧
      Many.Isolated.FlexYes hh S w u (FinalTests.tagged (gate D pm pq) w.win T) ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ ε z +
        magnitude (Many.flexGap hh S (FinalTests.tagged (gate D pm pq) w.win T) (vote m)) z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,small,le⟩ := flex_close (hh := hh) pm pq room ok sec D pr fast
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (Many.flexGap hh S T (missed D)))
  refine ⟨w,ε,small,flex_yes pm pq cover w T,fun z k pos ↦ ?_⟩
  rw [Phase.Private.flex_eq]
  refine (Cutoff.plus (le z k pos)).trans (add_le_add le_rfl ?_)
  simp only [magnitude,flex_bit (hh := hh) (S := S) pm pq cover]
  exact high z k pos

theorem raw_iff (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) (D : Library m q)
    (fast : RawFast q A) :
    UniformSmall (rawKI S hh A q) ↔ WindowSmall q (Many.rawGap hh S A q (missed D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have same := raw_close (hh := hh) pm pq room ok sec out D pr fast
  rw [Phase.Private.raw_eq,same.iff_small,window_iff]

theorem raw_windows (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) (cover : Includes D u)
    (fast : RawFast q A) :
    ∃ (w : Schedule q) (ε : Nat → ℝ≥0∞), Negligible ε ∧
      Many.Isolated.RawYes hh S w u (FinalTests.original (gate D pm pq) w.win A) ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ ε z +
        magnitude (Many.rawGap hh S (FinalTests.original (gate D pm pq) w.win A) q (vote m)) z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,small,le⟩ := raw_close (hh := hh) pm pq room ok sec out D pr fast
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (Many.rawGap hh S A q (missed D)))
  refine ⟨w,ε,small,raw_yes pm pq cover w A,fun z k pos ↦ ?_⟩
  rw [Phase.Private.raw_eq]
  refine (Cutoff.plus (le z k pos)).trans (add_le_add le_rfl ?_)
  simp only [magnitude,raw_bit (hh := hh) (S := S) pm pq cover]
  exact high z k pos

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
