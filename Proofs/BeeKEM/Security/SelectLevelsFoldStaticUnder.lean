module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticApprox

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pb : PolyBound bits)

theorem flex_zero (C : FlexCase P bits m q) (w : Schedule q)
    (yes : FlexFixed E w C.player) (z : Nat) :
    (Many.flexWeights hh S C.player z (w.win z)).value (excluded E z (w.win z)) = 0 := by
  apply Many.flex_zero
  intro j bit ω t no
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have good := yes z j.val (Derived.tags ω.1) G (Derived.transform (S.enc z) (S.decode z)) bit ω no.1
  exact no.2 ((E.rule z (w.win z)).moves (OriginalBudget.to_visible _) good)

include pm pq pb in
theorem FlexPass.under (pass : FlexPass hh S D)
    (sub : RealSub q (excluded D) (excluded E)) : FlexPass hh S E := by
  apply flex_approximate pm pq pb
  intro C w hit a
  refine ⟨D,pass,0,fun z _ _ _ ↦ ?_⟩
  have le := Many.flex_mono hh S C.player sub (w.pos z) (w.cap z)
  rw [flex_zero (hh := hh) (S := S) C w hit] at le
  simp only [nonpos_iff_eq_zero.mp le,mul_zero,zero_le]

theorem raw_zero (C : RawCase P bits m q) (w : Schedule q)
    (yes : RawFixed E w C.player) (z : Nat) :
    (Many.rawWeights hh S C.player q z (w.win z)).value (excluded E z (w.win z)) = 0 := by
  apply Many.raw_zero
  intro j bit ω t no
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have good := yes z j.val G Data.unchanged bit ω no.1
  exact no.2 ((E.rule z (w.win z)).moves (OriginalBudget.to_visible _) good)

include pm pq pb in
theorem RawPass.under (pass : RawPass hh S D)
    (sub : RealSub q (excluded D) (excluded E)) : RawPass hh S E := by
  apply raw_approximate pm pq pb
  intro C w hit a
  refine ⟨D,pass,0,fun z _ _ _ ↦ ?_⟩
  have le := Many.raw_mono hh S C.player q sub (w.pos z) (w.cap z)
  rw [raw_zero (hh := hh) (S := S) C w hit] at le
  simp only [nonpos_iff_eq_zero.mp le,mul_zero,zero_le]

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
