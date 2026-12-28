module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticResult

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

def Relative (D E : Condition m q) (u : Many.Test m q) :=
  ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 → ∀ ⦃t : Transcript (User (m z))⦄, Timing.Actual t.dag t.log →
    (E.rule z k).holds t → excluded D z k t → Many.someSlot u z k t

theorem keep_fixed {V : Suite} {n : Nat} {B : Player V n (m z)}
    {R : Survives.Property (m z)} (old : Fixed R k B)
    (test : Transcript (User (m z)) → Tick Bool) : Fixed R k (EndFilter.wrap test B) := by
  intro Ω G f bit ω
  rw [EndFilter.actual]
  dsimp only
  intro hit
  obtain ⟨eq,_⟩ := EndFilter.kept _ _ hit.2
  rw [eq] at hit ⊢
  exact old G f bit ω hit

section
variable {hh : ∀ z, 0 < h z} {S : Setup P bits} (pq : PolyBound q)

theorem Relative.flex (rel : Relative D E u) (C : FlexCase P bits m q)
    (w : Schedule q) (hit : FlexFixed E w C.player) :
    Many.Isolated.FlexYes hh S w u (Pinned.selectFlex pq w (gate D pq) C).player := by
  intro z j bit ω
  simp only [Pinned.selectFlex,FinalTests.flex_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint D pq w G (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer C.player j.val z (Derived.tags x)) bit ω
  intro yes
  have bad := pass yes
  apply rel (w.pos z) (w.cap z) _ _ bad
  · exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ (Derived.transform (S.enc z) (S.decode z))
  exact (E.rule z (w.win z)).moves (OriginalBudget.to_visible _)
    (keep_fixed (hit z j.val (Derived.tags ω.1)) ((gate D pq).run z (w.win z))
      G (Derived.transform (S.enc z) (S.decode z)) bit ω bad.1)

theorem Relative.raw (rel : Relative D E u) (C : RawCase P bits m q)
    (w : Schedule q) (hit : RawFixed E w C.player) :
    Many.Isolated.RawYes hh S w u (Pinned.selectRaw pq w (gate D pq) C).player := by
  intro z j bit ω
  simp only [Pinned.selectRaw,FinalTests.raw_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint D pq w G Data.unchanged
    (fun _ ↦ rawPlayer q C.player j.val z) bit ω
  intro yes
  have bad := pass yes
  apply rel (w.pos z) (w.cap z) _ _ bad
  · exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ Data.unchanged
  exact (E.rule z (w.win z)).moves (OriginalBudget.to_visible _)
    (keep_fixed (hit z j.val) ((gate D pq).run z (w.win z))
      G Data.unchanged bit ω bad.1)

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pb : PolyBound bits)

include pm pq pb in
theorem FlexPass.restrict (pass : FlexPass hh S D)
    (rel : Relative D E u) (test : FlexTarget hh S u) : FlexPass hh S E := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w hit
  obtain ⟨_,small,le⟩ := flex_transfer pm pq (PolyBound.const 0) pb D pass C.fast
  have yes := rel.flex (hh := hh) (S := S) pq C w hit
  have low := test (Pinned.selectFlex pq w (gate D pq) C) w yes
  refine (small.add low).mono fun z ↦ ?_
  have bound := le z _ (w.pos z)
  simp only [magnitude,show clipped q z (w.win z) = w.win z from min_eq_left (w.cap z)] at bound
  rw [Phase.Private.flex_eq]
  refine (Cutoff.plus bound).trans (add_le_add le_rfl ?_)
  rw [magnitude,← yes.rate]
  exact le_of_eq (by rw [Pinned.selectFlex]; dsimp only; rw [flex_gated])

include pm pq pb in
theorem RawPass.restrict (pass : RawPass hh S D)
    (rel : Relative D E u) (test : RawTarget hh S u) : RawPass hh S E := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w hit
  obtain ⟨_,small,le⟩ := raw_transfer pm pq (PolyBound.const 0) pb D pass C.fast
  have yes := rel.raw (hh := hh) (S := S) pq C w hit
  have low := test (Pinned.selectRaw pq w (gate D pq) C) w yes
  refine (small.add low).mono fun z ↦ ?_
  have bound := le z _ (w.pos z)
  simp only [magnitude,show clipped q z (w.win z) = w.win z from min_eq_left (w.cap z)] at bound
  rw [Phase.Private.raw_eq]
  refine (Cutoff.plus bound).trans (add_le_add le_rfl ?_)
  rw [magnitude,← yes.rate]
  exact le_of_eq (by rw [Pinned.selectRaw]; dsimp only; rw [raw_gated])

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
