module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeCost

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

def Scarce (W : Attention.Law m) (p : Nat → Test m q) :=
  ∀ a : Nat, ∃ b, Accuracy a (Attention.mass q W (someSlot (p b)))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pb : PolyBound bits)
include pm pq room pb

variable (pr : PolyBound r)
include pr

section
variable (one : Immediate.FlexCheck S m (expanded m q)) (fast : FlexFast T)
include one fast

theorem flex_near (D : Library m q) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ flexGap hh S T (excluded D) z (clipped q z k)) := by
  refine ((window_iff _ _).mpr (flex_covered (hh := hh) pm pq room pb one D pr fast)).mono
    fun z k _ ↦ ?_
  simp only [magnitude,Disclosure.flex_capped (q := q) hh S T z k,flex_split hh S D,add_sub_cancel_left,le_refl]

theorem flex_small {p : Nat → Test m q} (C : ∀ b, ∃ D : Library m q, Covers D (p b))
    (few : Scarce (flexWeights hh S T) p) : UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  choose D cover using C
  refine Pinned.approximate (r := fun b ↦ flexGap hh S T (excluded (D b)))
    (fun b ↦ flex_near pm pq room pb pr one fast (D b)) ?_
  intro s a
  obtain ⟨b,l,low⟩ := few a
  refine ⟨b,l,fun z hz ↦ ?_⟩
  have bound := flex_weight hh S T (cover b).sub (z := z) (s.pos z)
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [cap] at bound
  exact (mul_le_mul_right bound _).trans (low z hz _ (s.pos z))

end

section
variable (one : Immediate.RawCheck S m (expanded m q)) (fast : RawFast q A)
include one fast

theorem raw_near (D : Library m q) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ rawGap hh S A q (excluded D) z (clipped q z k)) := by
  refine ((window_iff _ _).mpr (raw_covered (hh := hh) pm pq room pb one D pr fast)).mono
    fun z k _ ↦ ?_
  simp only [magnitude,Disclosure.raw_capped (q := q) hh S A z k,raw_split hh S D,add_sub_cancel_left,le_refl]

theorem raw_small {p : Nat → Test m q} (C : ∀ b, ∃ D : Library m q, Covers D (p b))
    (few : Scarce (rawWeights hh S A q) p) : UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  choose D cover using C
  refine Pinned.approximate (r := fun b ↦ rawGap hh S A q (excluded (D b)))
    (fun b ↦ raw_near pm pq room pb pr one fast (D b)) ?_
  intro s a
  obtain ⟨b,l,low⟩ := few a
  refine ⟨b,l,fun z hz ↦ ?_⟩
  have bound := raw_weight hh S A q (cover b).sub (z := z) (s.pos z)
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [cap] at bound
  exact (mul_le_mul_right bound _).trans (low z hz _ (s.pos z))

end

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
