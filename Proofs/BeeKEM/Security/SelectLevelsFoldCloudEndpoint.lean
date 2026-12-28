module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCloudGate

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

namespace Isolated

open Attention (Law)
open Finset
variable {W : Law m} {u : Test m q} {E : Library m q}

open Cutoff (vote)
variable {S : Setup P bits} {hh : ∀ z, 0 < h z} (pm : PolyBound m) (pq : PolyBound q)

def FlexYes (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q) (u : Test m q)
    (T : Tagged P bits m q σ r) :=
  ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x)) (s.win z) bit ω
      t.guess = true → someSlot u z (s.win z) t

theorem flex_yes (C : Covers D u) (s : Schedule q) (T : Tagged P bits m q σ r) :
    FlexYes hh S s u (FinalTests.tagged (gate D pm pq) s.win T) := by
  intro z j bit ω
  simp only [FinalTests.flex_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint D pm pq s G (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer T j.val z (Derived.tags x)) bit ω
  intro yes
  apply C.missed (s.cap z) _ (pass yes)
  exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ (Derived.transform (S.enc z) (S.decode z))

def RawYes (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q) (u : Test m q)
    (A : Phase.Private.Original P bits m σ r) :=
  ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        Data.unchanged (fun _ ↦ rawPlayer q A j.val z) (s.win z) bit ω
      t.guess = true → someSlot u z (s.win z) t

theorem raw_yes (C : Covers D u) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) :
    RawYes hh S s u (FinalTests.original (gate D pm pq) s.win A) := by
  intro z j bit ω
  simp only [FinalTests.raw_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint D pm pq s G Data.unchanged
    (fun _ ↦ rawPlayer q A j.val z) bit ω
  intro yes
  apply C.missed (s.cap z) _ (pass yes)
  exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ Data.unchanged

end Isolated

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
