module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignBoth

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

open Storage.Branch.Cells (initial)

theorem side (F : Score m) (add : ∀ z k, Additive (F z k)) (D : Library m q) (u : Test m q)
    (R d : Nat) (τ : Nat → Nat → ℝ) (nn : ∀ z k, 0 ≤ τ z k)
    (v : Bool) (z k : Nat) (i : Slot (q z)) :
    ∃ B : Word (m z) (q z) d → Storage.Table (m z) (q z),
      ¬ Tall F D u R d τ z k i v →
      ∀ E : Fin (width D R d z) → Storage.Table (m z) (q z),
        (∀ t, initial E k i t → slice u z k i t ∧ ¬∃ w, (defects (B w) k i t).card ≤ R) →
          Storage.Branch.Cells.oriented v (F z k) (initial E k i) ≤ length (m z) (q z) d * τ z k := by
  by_cases yes : Tall F D u R d τ z k i v
  · exact ⟨fun _ _ _ ↦ false,fun no ↦ (no yes).elim⟩
  obtain ⟨A,e,small,inc⟩ := Storage.Branch.Cells.build
    (Storage.Branch.Cells.positive_empty (add z k) (nn z k)) Storage.Branch.Cells.positive_up yes
  refine ⟨fun w ↦ A w i,fun _ E avoid ↦
    Storage.Branch.Cells.first_sum (B := E) (add z k) small inc ?_⟩
  intro t first
  obtain ⟨hit,no⟩ := avoid t first
  exact ⟨hit,fun ⟨w,near⟩ ↦ no ⟨w,near i rfl⟩⟩

def Clear (F : Score m) (D : Library m q) (u : Test m q) (R d : Nat)
    (τ : Nat → Nat → ℝ) (z k : Nat) :=
  ∀ i v, ¬ Tall F D u R d τ z k i v

theorem bound (F : Score m) (add : ∀ z k, Additive (F z k)) (C : Covers D u)
    (pm : PolyBound m) (pq : PolyBound q) (R d : Nat) (τ : Nat → Nat → ℝ) (nn : ∀ z k, 0 ≤ τ z k) :
    ∃ E : Library m q, E.size = width D R d ∧
      ∀ z k, k ≤ q z+2 → Clear F D u R d τ z k →
        |F z k (fun t ↦ Timing.Actual t.dag t.log ∧ excluded E z k t)| ≤ scale m q d z * τ z k := by
  choose B low using side F add D u R d τ nn
  let A : Bool → Batch m q d := fun v z k w i ↦ B v z k i w
  let E := attach D pm pq R A
  refine ⟨E,rfl,fun z k cap stop ↦ ?_⟩
  have each (v : Bool) : Storage.Branch.Cells.oriented v (F z k) (fun t ↦ Timing.Actual t.dag t.log ∧ excluded E z k t) ≤
      scale m q d z * τ z k := by
    have localBound (i : Slot (q z)) :
        Storage.Branch.Cells.oriented v (F z k) (initial (E.entry z) k i) ≤ length (m z) (q z) d * τ z k :=
      low v z k i (stop i v) (E.entry z) fun _ ↦ avoid D pm pq R d cap C A v
    have all := Storage.Branch.Cells.total (Storage.Branch.Cells.oriented_add (add z k) v)
      (Storage.Branch.Cells.unique_initial (E.entry z) k)
      (Storage.Branch.Cells.initial_iff (E.entry z) k) localBound
    simpa only [excluded,scale,Nat.cast_mul,mul_assoc,Slot,Fintype.card_fin] using all
  exact abs_le.mpr ⟨neg_le.mp (each false),each true⟩

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
