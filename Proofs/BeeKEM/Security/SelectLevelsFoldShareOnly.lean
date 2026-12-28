module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareSum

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

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

open Folded
open Cuts (Full)
open CountTests (denied)

namespace Wallet

variable {W : Law m} {u : Event m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Attention (SlowClose)

variable (pr : PolyBound r)
include room ok pr

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
    (fast : FlexFast T)
include sec fast

theorem flex_slow :
    SlowClose q (fun z k ↦ totalFlex hh S T z k - Many.flexGap hh S T (conflict m q) z (clipped q z k))
      (fun R ↦ Many.flexGap hh S T (anyAt (clear (rest (Many.flexWeights hh S T) pq R)))) := by
  obtain ⟨U,grow,step⟩ := Share.flex_slow (hh := hh) (S := S) pm pq ok.bits pr fast
    (fun _ ↦ Share.flex_pass pm pq room ok sec _)
  refine ⟨U,grow,fun R rise le ↦ remove (step R rise le) ?_⟩
  intro z k
  exact flex_split (book (Many.flexWeights hh S T) pq (R z)) T z (clipped q z k)

theorem flex_isolate :
    ∃ u : Event m q, Diffuse (Many.flexWeights hh S T) u ∧
      Residual.Close (fun z k ↦ totalFlex hh S T z k - Many.flexGap hh S T (conflict m q) z (clipped q z k))
        (fun z k ↦ Many.flexGap hh S T (anyAt (clear u)) z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (flex_slow (hh := hh) pm pq room ok pr sec fast).some
  exact ⟨_,diffuse_rest _ pq grow.2.2,close⟩

theorem flex_only (good : Directories (away (Many.flexWeights hh S T) q) q) :
    Residual.Close (totalFlex hh S T) (fun z k ↦ Many.flexGap hh S T (conflict m q) z (clipped q z k)) := by
  obtain ⟨u,thin,close⟩ := flex_isolate (hh := hh) pm pq room ok pr sec fast
  exact close.transfer (small_of_weights (small_clear pq thin good) (Many.flex_le hh S T _))

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
    (fast : RawFast q A)
include sec out fast

theorem raw_slow :
    SlowClose q (fun z k ↦ totalRaw m q h hh S A z k - Many.rawGap hh S A q (conflict m q) z (clipped q z k))
      (fun R ↦ Many.rawGap hh S A q (anyAt (clear (rest (Many.rawWeights hh S A q) pq R)))) := by
  obtain ⟨U,grow,step⟩ := Share.raw_slow (hh := hh) (S := S) pm pq ok.bits pr fast
    (fun _ ↦ Share.raw_pass pm pq room ok sec out _)
  refine ⟨U,grow,fun R rise le ↦ remove (step R rise le) ?_⟩
  intro z k
  exact raw_split (book (Many.rawWeights hh S A q) pq (R z)) A z (clipped q z k)

theorem raw_isolate :
    ∃ u : Event m q, Diffuse (Many.rawWeights hh S A q) u ∧
      Residual.Close (fun z k ↦ totalRaw m q h hh S A z k - Many.rawGap hh S A q (conflict m q) z (clipped q z k))
        (fun z k ↦ Many.rawGap hh S A q (anyAt (clear u)) z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (raw_slow (hh := hh) pm pq room ok pr sec out fast).some
  exact ⟨_,diffuse_rest _ pq grow.2.2,close⟩

theorem raw_only (good : Directories (away (Many.rawWeights hh S A q) q) q) :
    Residual.Close (totalRaw m q h hh S A) (fun z k ↦ Many.rawGap hh S A q (conflict m q) z (clipped q z k)) := by
  obtain ⟨u,thin,close⟩ := raw_isolate (hh := hh) pm pq room ok pr sec out fast
  exact close.transfer (small_of_weights (small_clear pq thin good) (Many.raw_le hh S A q _))

end

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
