module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionFinite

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

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

namespace FiniteChoice

open Finset
variable {n : Nat} (B : Fin (n+1) → Condition m q)
    (j : Nat → Fin (n+1))

theorem at_choice (m q : Nat → Nat) (z k : Nat) :
    FinalTests.event (chooseAt j (j z) m q) z k = Game.Accept k true := by
  funext t
  simp [FinalTests.event,EndFilter.scored,chooseAt]

include pq

theorem flex_switch (ok : ∀ a, FlexPass hh S (B a)) :
    FlexPass hh S ((family B).useOne j) := by
  intro C w hit
  let Y := fun a ↦ selectFlex pq w (chooseAt j a m q) C
  let p := fun a z ↦ flexKI S hh (Y a).player z (w.win z)
  have small : ∀ a, Negligible (p a) :=
    fun a ↦ ok a (Y a) w (flex_fixed B j a pq C hit)
  refine (Negligible.sum_finset (p := p) univ (fun a _ ↦ small a)).mono fun z ↦ ?_
  refine le_trans ?_ (single_le_sum (f := fun a ↦ p a z) (fun _ _ ↦ bot_le) (mem_univ (j z)))
  dsimp only [p,Y]
  rw [Pinned.flex_rate,Division.flex_identity]
  change _ ≤ ENNReal.ofReal |flexScore hh S C z (w.win z)
    (FinalTests.event (chooseAt j (j z) m q) z (w.win z))|
  rw [at_choice]

theorem flex_combine (ok : ∀ a, FlexPass hh S (B a)) :
    FlexPass hh S ((family B).condition pq) :=
  ((family B).division pq).flex_pass pq (fun a ↦ flex_switch pq B a ok)

theorem raw_switch (ok : ∀ a, RawPass hh S (B a)) :
    RawPass hh S ((family B).useOne j) := by
  intro C w hit
  let Y := fun a ↦ selectRaw pq w (chooseAt j a m q) C
  let p := fun a z ↦ rawKI S hh (Y a).player q z (w.win z)
  have small : ∀ a, Negligible (p a) :=
    fun a ↦ ok a (Y a) w (raw_fixed B j a pq C hit)
  refine (Negligible.sum_finset (p := p) univ (fun a _ ↦ small a)).mono fun z ↦ ?_
  refine le_trans ?_ (single_le_sum (f := fun a ↦ p a z) (fun _ _ ↦ bot_le) (mem_univ (j z)))
  dsimp only [p,Y]
  rw [Pinned.raw_rate,Division.raw_identity]
  change _ ≤ ENNReal.ofReal |rawScore hh S C z (w.win z)
    (FinalTests.event (chooseAt j (j z) m q) z (w.win z))|
  rw [at_choice]

theorem raw_combine (ok : ∀ a, RawPass hh S (B a)) :
    RawPass hh S ((family B).condition pq) :=
  ((family B).division pq).raw_pass pq (fun a ↦ raw_switch pq B a ok)

end FiniteChoice

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
