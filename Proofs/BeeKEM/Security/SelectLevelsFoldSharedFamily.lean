module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedRare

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

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

namespace Column

open Isolated (near far)
open Cutoff (vote)

namespace Shared

variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

abbrev Gates (m q : Nat → Nat) (d : Nat) := Label d → Spot.Test m q

def flex_family (C : FlexCase P bits m q) (s : Schedule q) (gates : Gates m q d) (l : Label d) :=
  FinalTests.tagged (gates l) s.win C.player

theorem flex_before (C : FlexCase P bits m q) (s : Schedule q) (gates : Gates m q d)
    (l : Label d) : Target.FlexBefore C.d (flex_family C s gates l) :=
  FinalTests.flex_before C.before _ _

def raw_family (C : RawCase P bits m q) (s : Schedule q) (gates : Gates m q d) (l : Label d) :=
  FinalTests.original (gates l) s.win C.player

theorem raw_before (C : RawCase P bits m q) (s : Schedule q) (gates : Gates m q d)
    (l : Label d) : Target.RawBefore C.d (raw_family C s gates l) :=
  FinalTests.raw_before C.before _ _
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexValid (hh : ∀ z, 0 < h z) (S : Setup P bits) (H : Exempt m) (u : Test m q)
    (b : Nat) (L : Nat → Nat) (s : Schedule q) (c : Target.Selectors m q) (Y : Label d → Tagged P bits m q σ r) :=
  ∃ J : Regions m d, Fixed H s (position c) J u ∧
    (∀ z l t, J z l t → Target.At (c z) 0 t.log) ∧
    (∀ l, Isolated.FlexYes hh S s (require (position c) J l) (Y l)) ∧
    Rare (fun l ↦ flexWeights hh S (Y l)) s (position c) b L

theorem flex_valid {Y : Label d → Tagged P bits m q σ r} (before : ∀ l, Target.FlexBefore c (Y l))
    (good : FlexSet hh S H u b L s Y) : FlexValid hh S H u b L s c Y := by
  obtain ⟨I,J,ok,each,low⟩ := good
  have yes := fun l ↦ (each l).2
  refine ⟨restrict c J,narrow c ok,fun _ _ _ h ↦ h.2,?_,flex_rare before yes low⟩
  intro l z j bit ω t h
  exact (flex_move (before l) (yes l) z j bit ω h).2

theorem flex_shows {C : FlexCase P bits m q} {gates : Gates m q d}
    (good : FlexValid hh S H u b L s C.d (flex_family C s gates)) (l : Label d) :
    Isolated.FlexYes hh S s u (flex_family C s gates l) := by
  obtain ⟨J,ok,_,yes,_⟩ := good
  intro z j bit ω t h
  obtain ⟨_,hit,eq,mem⟩ := yes l z j bit ω h
  rw [eq] at hit
  exact ⟨_,hit,(ok.1 z l _ mem).2.2⟩

def RawValid (hh : ∀ z, 0 < h z) (S : Setup P bits) (H : Exempt m) (u : Test m q)
    (b : Nat) (L : Nat → Nat) (s : Schedule q) (c : Target.Selectors m q) (Y : Label d → Phase.Private.Original P bits m σ r) :=
  ∃ J : Regions m d, Fixed H s (position c) J u ∧
    (∀ z l t, J z l t → Target.At (c z) 0 t.log) ∧
    (∀ l, Isolated.RawYes hh S s (require (position c) J l) (Y l)) ∧
    Rare (fun l ↦ rawWeights hh S (Y l) q) s (position c) b L

theorem raw_valid {Y : Label d → Phase.Private.Original P bits m σ r} (before : ∀ l, Target.RawBefore c (Y l))
    (good : RawSet hh S H u b L s Y) : RawValid hh S H u b L s c Y := by
  obtain ⟨I,J,ok,each,low⟩ := good
  have yes := fun l ↦ (each l).2
  refine ⟨restrict c J,narrow c ok,fun _ _ _ h ↦ h.2,?_,raw_rare before yes low⟩
  intro l z j bit ω t h
  exact (raw_move (before l) (yes l) z j bit ω h).2

theorem raw_shows {C : RawCase P bits m q} {gates : Gates m q d}
    (good : RawValid hh S H u b L s C.d (raw_family C s gates)) (l : Label d) :
    Isolated.RawYes hh S s u (raw_family C s gates l) := by
  obtain ⟨J,ok,_,yes,_⟩ := good
  intro z j bit ω t h
  obtain ⟨_,hit,eq,mem⟩ := yes l z j bit ω h
  rw [eq] at hit
  exact ⟨_,hit,(ok.1 z l _ mem).2.2⟩

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
