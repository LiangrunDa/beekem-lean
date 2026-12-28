module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOutputPrecise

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

namespace Output

open Attention (Law)
open Cutoff (vote)
open Many.Trees.Signed.Leaf.Pack.Column (flex_weight raw_weight)
open Pinned (selectFlex selectRaw)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {F : Nat → Trials m} (pb : PolyBound bits)
include pm pq pb

theorem flex_iff
    (reduce : ∀ (W : Law m) (w : Schedule q) (a b : Nat),
      ∃ D : Condition m q, FlexPass hh S D ∧ Thin (F b) w W a b D) :
    FlexTarget hh S u ↔ FlexLimit hh S F u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine ⟨flex_limit,?_⟩
  intro test C w yes a
  obtain ⟨b,_,stop⟩ := test C.d w (a+1)
  obtain ⟨D,pass,thin⟩ := reduce (Many.flexWeights hh S C.player) w (a+1) b
  let B := selectFlex pq w (gate D pq) C
  have keep : Many.Isolated.FlexYes hh S w u B.player :=
    flex_keep (C := C) pq w yes (gate D pq)
  have low := flex_precise (a := a+1) (b := b) (F := F b) pq B w keep stop
    (thin_after _ w _ _ _ pq thin _ (flex_weight C.player (gate D pq) w))
  obtain ⟨ε,small,bound⟩ := flex_transfer pm pq (PolyBound.const 0) pb D pass C.fast
  have one : Accuracy (a+1) (fun z _ ↦ ε z) := by
    obtain ⟨N,late⟩ := small (a+1)
    exact ⟨N,fun z hz _ _ ↦ late z hz⟩
  have two : Accuracy (a+1) (fun z _ ↦ flexKI S hh B.player z (w.win z)) := by
    obtain ⟨N,late⟩ := low
    exact ⟨N,fun z hz _ _ ↦ late z hz⟩
  obtain ⟨N,late⟩ := one.add two
  refine ⟨N,fun z hz ↦ le_trans (mul_le_mul_right ?_ _) (late z hz 1 le_rfl)⟩
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  have le := bound z _ (w.pos z)
  simp only [magnitude,cut] at le
  change magnitude (Many.flexGap hh S C.player (vote m)) z (w.win z) ≤
    ε z + flexKI S hh B.player z (w.win z)
  rw [magnitude,← yes.rate,Phase.Private.flex_eq,magnitude]
  have eq := flex_gated (S := S) (hh := hh) pq D w C.player z
  exact (Cutoff.plus le).trans (add_le_add le_rfl (le_of_eq (by rw [← eq]; rfl)))

theorem raw_iff
    (reduce : ∀ (W : Law m) (w : Schedule q) (a b : Nat),
      ∃ D : Condition m q, RawPass hh S D ∧ Thin (F b) w W a b D) :
    RawTarget hh S u ↔ RawLimit hh S F u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine ⟨raw_limit,?_⟩
  intro test C w yes a
  obtain ⟨b,_,stop⟩ := test C.d w (a+1)
  obtain ⟨D,pass,thin⟩ := reduce (Many.rawWeights hh S C.player q) w (a+1) b
  let B := selectRaw pq w (gate D pq) C
  have keep : Many.Isolated.RawYes hh S w u B.player :=
    raw_keep (C := C) pq w yes (gate D pq)
  have low := raw_precise (a := a+1) (b := b) (F := F b) pq B w keep stop
    (thin_after _ w _ _ _ pq thin _ (raw_weight C.player (gate D pq) w))
  obtain ⟨ε,small,bound⟩ := raw_transfer pm pq (PolyBound.const 0) pb D pass C.fast
  have one : Accuracy (a+1) (fun z _ ↦ ε z) := by
    obtain ⟨N,late⟩ := small (a+1)
    exact ⟨N,fun z hz _ _ ↦ late z hz⟩
  have two : Accuracy (a+1) (fun z _ ↦ rawKI S hh B.player q z (w.win z)) := by
    obtain ⟨N,late⟩ := low
    exact ⟨N,fun z hz _ _ ↦ late z hz⟩
  obtain ⟨N,late⟩ := one.add two
  refine ⟨N,fun z hz ↦ le_trans (mul_le_mul_right ?_ _) (late z hz 1 le_rfl)⟩
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  have le := bound z _ (w.pos z)
  simp only [magnitude,cut] at le
  change magnitude (Many.rawGap hh S C.player q (vote m)) z (w.win z) ≤
    ε z + rawKI S hh B.player q z (w.win z)
  rw [magnitude,← yes.rate,Phase.Private.raw_eq,magnitude]
  have eq := raw_gated (S := S) (hh := hh) pq D w C.player z
  exact (Cutoff.plus le).trans (add_le_add le_rfl (le_of_eq (by rw [← eq]; rfl)))

end Output

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
