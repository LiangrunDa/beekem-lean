module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeSmall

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

def Short (m q : Nat → Nat) (b : Nat) : Test m q :=
  fun z k i t ↦ ∃ s : Finset (User (m z)), s.card ≤ b ∧
    Storage.Personal.bits s k i t ≤ Nat.log 2 z * b

theorem short_not_long (pos : 0 < z) (yes : Short m q b z k i t) : ¬ long m q b z k i t := by
  obtain ⟨s,few,le⟩ := yes
  exact fun no ↦ le.not_gt (no pos s few)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {p : PublicEvent m}

theorem flex_zero (T : Tagged P bits m q σ r)
    (no : ∀ (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x)) k bit ω
      ¬ p z k t) : (flexWeights hh S T z k).value (p z k) = 0 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold flexWeights
  change (∑ j : Fin (Phase.Private.count r z),
    (Replay.jointWeight (q := q z) (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)).value (p z k)) / _ = 0
  rw [Finset.sum_eq_zero,ENNReal.zero_div]
  intro j _
  have le := (Replay.joint_compare (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z) (p z k)).2
  rw [Replay.event_zero _ _ _ _ _ _ _ _ (no j)] at le
  simpa only [Registration.active,ite_self,add_zero,nonpos_iff_eq_zero] using le

include pm pq room in
theorem flex_short (pb : PolyBound bits) (pr : PolyBound r)
    (one : Immediate.FlexCheck S m (expanded m q)) (fast : FlexFast T) (b l : Nat)
    (low : ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x)) k bit ω
      ∀ i : Slot (q z), Screen.Accept k i.val t → Short m q b z k i t) :
    UniformSmall (flexKI S hh T) := by
  refine flex_small pm pq room pb pr one fast (p := long m q)
    (fun c ↦ ⟨_,long_covers pm pq c⟩) ?_
  intro a
  refine ⟨b,max 1 l,fun z hz k pos ↦ ?_⟩
  unfold Attention.mass
  rw [flex_zero T (p := someSlot (long m q b)) ?_,mul_zero]
  · exact bot_le
  rintro j bit ω t ⟨i,hit,bad⟩
  exact short_not_long (by omega) (low z (by omega) _ (clipped_pos q z pos) (clipped_le q z k)
    j bit ω i hit) bad

theorem raw_zero (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (no : ∀ (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        Data.unchanged (fun _ ↦ rawPlayer q A j.val z) k bit ω
      ¬ p z k t) : (rawWeights hh S A q z k).value (p z k) = 0 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold rawWeights
  change (∑ j : Fin (Phase.Private.count r z),
    (Replay.jointWeight (q := q z) (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z)).value (p z k)) / _ = 0
  rw [Finset.sum_eq_zero,ENNReal.zero_div]
  intro j _
  have le := (Replay.joint_compare (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z) (p z k)).2
  rw [Replay.event_zero (q := q z) (hh z) (S.K z) (S.e z) Data.unchanged k
    (fun _ ↦ rawPlayer q A j.val z) (S.S z) (p z k) (no j)] at le
  simpa only [Registration.active,ite_self,add_zero,nonpos_iff_eq_zero] using le

include pm pq room in
theorem raw_short (pb : PolyBound bits) (pr : PolyBound r)
    (one : Immediate.RawCheck S m (expanded m q)) (fast : RawFast q A) (b l : Nat)
    (low : ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        Data.unchanged (fun _ ↦ rawPlayer q A j.val z) k bit ω
      ∀ i : Slot (q z), Screen.Accept k i.val t → Short m q b z k i t) :
    UniformSmall (rawKI S hh A q) := by
  refine raw_small pm pq room pb pr one fast (p := long m q)
    (fun c ↦ ⟨_,long_covers pm pq c⟩) ?_
  intro a
  refine ⟨b,max 1 l,fun z hz k pos ↦ ?_⟩
  unfold Attention.mass
  rw [raw_zero A q (p := someSlot (long m q b)) ?_,mul_zero]
  · exact bot_le
  rintro j bit ω t ⟨i,hit,bad⟩
  exact short_not_long (by omega) (low z (by omega) _ (clipped_pos q z pos) (clipped_le q z k)
    j bit ω i hit) bad

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
