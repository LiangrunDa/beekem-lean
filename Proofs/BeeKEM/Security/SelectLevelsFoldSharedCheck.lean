module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedWindows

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

open Storage.Branch.Cells (initial)
open Pinned (Schedule)
variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

open Storage.Branch.Cells.Local (nodes leaves)
variable {w : Nat → Bool}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ a : Nat, ∃ b ≥ a, ∃ d ≥ a+1, ∃ (R : Nat) (H : Exempt m),
    (∀ z, (H z).card ≤ R) ∧
      ∀ (C : FlexCase P bits m q) (s : Schedule q) (gates : Gates m q d),
        FlexValid hh S H (high m q b) b (fun z ↦ z^b) s C.d (flex_family C s gates) →
          ∃ l : Nat, ∀ z ≥ l, (z : ℝ≥0∞)^a *
            (leaves (m z) (q z) d * gain s (fun z ↦ sign (totalFlex hh S C.player z (s.win z)))
              (fun l ↦ flexEvent hh S C (label gates l)) z) ≤ 1

include pq in
theorem flex_low (all : Target.FlexTest hh S m q) (C : FlexCase P bits m q) (s : Schedule q)
    (w : Nat → Bool) (gates : Gates m q d)
    (good : FlexValid hh S H u b L s C.d (flex_family C s gates)) :
    Negligible fun z ↦ gain s w (fun l ↦ flexEvent hh S C (label gates l)) z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let l : Label d := fun _ ↦ false
  have low := (all C.d (flex_family C s gates l) (FinalTests.flex_fast pq C.fast _ s.pos)
    (flex_before C s gates l)).schedule s.win s.pos
  rw [Phase.Private.flex_eq] at low
  refine low.mono fun z ↦ ?_
  rw [← flex_score]
  refine (gain_le _ _ _ _ l).trans ?_
  rw [magnitude,magnitude,(flex_shows good l).rate]

def RawCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ a : Nat, ∃ b ≥ a, ∃ d ≥ a+1, ∃ (R : Nat) (H : Exempt m),
    (∀ z, (H z).card ≤ R) ∧
      ∀ (C : RawCase P bits m q) (s : Schedule q) (gates : Gates m q d),
        RawValid hh S H (high m q b) b (fun z ↦ z^b) s C.d (raw_family C s gates) →
          ∃ l : Nat, ∀ z ≥ l, (z : ℝ≥0∞)^a *
            (leaves (m z) (q z) d * gain s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z)))
              (fun l ↦ rawEvent hh S C (label gates l)) z) ≤ 1

include pq in
theorem raw_low (all : Target.RawTest hh S m q) (C : RawCase P bits m q) (s : Schedule q)
    (w : Nat → Bool) (gates : Gates m q d)
    (good : RawValid hh S H u b L s C.d (raw_family C s gates)) :
    Negligible fun z ↦ gain s w (fun l ↦ rawEvent hh S C (label gates l)) z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let l : Label d := fun _ ↦ false
  have low := (all C.d (raw_family C s gates l) (FinalTests.raw_fast pq C.fast _ s.pos)
    (raw_before C s gates l)).schedule s.win s.pos
  rw [Phase.Private.raw_eq] at low
  refine low.mono fun z ↦ ?_
  rw [← raw_score]
  refine (gain_le _ _ _ _ l).trans ?_
  rw [magnitude,magnitude,(raw_shows good l).rate]

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
