module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeCount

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

open Storage.Personal (mixed reads per)

def Light (m q : Nat → Nat) (u c d : Nat) : Test m q :=
  fun z k i t ↦ ∃ s : Finset (User (m z)), s.card ≤ u ∧
    (Storage.Personal.active k i t \ s).card ≤ Nat.log 2 z * c ∧
    ∀ x ∈ mixed s k i t, (reads k i t x).card ≤ d

theorem light_short {u c d : Nat} (ok : Light m q u c d z k i t) :
    Short m q (max u (c * per d)) z k i t := by
  obtain ⟨s,size,count,bound⟩ := ok
  refine ⟨s,size.trans (le_max_left ..),(Storage.Personal.bits_le bound).trans ?_⟩
  apply le_trans (Nat.mul_le_mul_right _ count)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (le_max_right ..)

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

theorem flex_light (pr : PolyBound r) (one : Immediate.FlexCheck S m (expanded m q))
    (fast : FlexFast T) (u c d l : Nat)
    (low : ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x)) k bit ω
      ∀ i : Slot (q z), Screen.Accept k i.val t → Light m q u c d z k i t) :
    UniformSmall (flexKI S hh T) :=
  flex_short pm pq room pb pr one fast (max u (c * per d)) l fun z hz k pos cap j bit ω i hit ↦
    light_short (low z hz k pos cap j bit ω i hit)

theorem raw_light (pr : PolyBound r) (one : Immediate.RawCheck S m (expanded m q))
    (fast : RawFast q A) (u c d l : Nat)
    (low : ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        Data.unchanged (fun _ ↦ rawPlayer q A j.val z) k bit ω
      ∀ i : Slot (q z), Screen.Accept k i.val t → Light m q u c d z k i t) :
    UniformSmall (rawKI S hh A q) :=
  raw_short pm pq room pb pr one fast (max u (c * per d)) l fun z hz k pos cap j bit ω i hit ↦
    light_short (low z hz k pos cap j bit ω i hit)

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
