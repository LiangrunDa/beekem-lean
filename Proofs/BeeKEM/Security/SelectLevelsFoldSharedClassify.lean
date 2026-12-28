module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedFamily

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

def Classification {U : Type} (t : Transcript U) (Y : Label d → Transcript U) :=
  (∀ l, Y l = {t with guess := (Y l).guess} ∧ ((Y l).guess = true → Y l = t)) ∧
    ∀ l r, (Y l).guess = true → (Y r).guess = true → l = r

theorem distinct (ok : Fixed H s I J u) (l r : Label d) (left : J z l t) (right : J z r t) :
    l = r := by
  by_contra ne
  obtain ⟨log,hit,_⟩ := ok.1 z l t left
  have yes := Storage.select_matches log hit
  exact (ok.2 z _ _ ne).conflict _ left right yes yes

theorem classify (ok : Fixed H s I J u) (Y : Label d → Transcript (User (m z)))
    (F : Label d → EndFilter.Test (User (m z))) (eq : ∀ l, Y l = EndFilter.accept (F l) t)
    (yes : ∀ l, (Y l).guess = true → someSlot (require I J l) z (s.win z) (Y l)) :
    Classification t Y := by
  have same (l) (h : (Y l).guess = true) : Y l = t := by
    rw [eq] at h ⊢
    exact (EndFilter.kept _ _ h).1
  have mem (l) (h : (Y l).guess = true) : J z l t := by
    obtain ⟨_,_,_,hit⟩ := yes l h
    rwa [same l h] at hit
  exact ⟨fun l ↦ ⟨by rw [eq]; rfl,same l⟩,
    fun l r hl hr ↦ distinct ok _ _ (mem l hl) (mem r hr)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem flex_classify {C : FlexCase P bits m q} {gates : Gates m q d}
    (good : FlexValid hh S H u b L s C.d (flex_family C s gates)) (z : Nat)
    (bit : Bool) (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :
    let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
    Classification (Endpoint.run G (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer C.player 0 z (Derived.tags x)) (s.win z) bit ω)
      (fun l ↦ Endpoint.run G (Derived.transform (S.enc z) (S.decode z))
        (fun x ↦ flexPlayer (flex_family C s gates l) 0 z (Derived.tags x)) (s.win z) bit ω) := by
  obtain ⟨J,ok,_,yes,_⟩ := good
  intro G
  refine classify ok _ (fun l ↦ (gates l).run z (s.win z)) ?_ ?_
  · intro l
    simp only [flex_family,FinalTests.flex_player,EndFilter.run_filter]
  exact fun l ↦ yes l z ⟨0,Phase.Private.positive _ _⟩ bit ω

theorem raw_classify {C : RawCase P bits m q} {gates : Gates m q d}
    (good : RawValid hh S H u b L s C.d (raw_family C s gates)) (z : Nat)
    (bit : Bool) (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :
    let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
    Classification (Endpoint.run G Data.unchanged
      (fun _ ↦ rawPlayer q C.player 0 z) (s.win z) bit ω)
      (fun l ↦ Endpoint.run G Data.unchanged
        (fun _ ↦ rawPlayer q (raw_family C s gates l) 0 z) (s.win z) bit ω) := by
  obtain ⟨J,ok,_,yes,_⟩ := good
  intro G
  refine classify ok _ (fun l ↦ (gates l).run z (s.win z)) ?_ ?_
  · intro l
    simp only [raw_family,FinalTests.raw_player,EndFilter.run_filter]
  exact fun l ↦ yes l z ⟨0,Phase.Private.positive _ _⟩ bit ω

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
