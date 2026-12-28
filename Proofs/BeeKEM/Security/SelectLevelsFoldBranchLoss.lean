module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchHeight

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

open Finset
variable {τ : Nat → Nat → ℝ≥0∞}

def slice (u : Test m q) (z k : Nat) (i : Slot (q z)) : Storage.Branch.Event (m z) :=
  fun t ↦ Timing.Actual t.dag t.log ∧ Screen.Accept k i.val t ∧ u z k i t

def Deep (W : Law m) (u : Test m q) (R d : Nat) (τ : Nat → Nat → ℝ≥0∞)
    (z k : Nat) (i : Slot (q z)) :=
  Fork (Storage.Branch.focus i) k R (Storage.Branch.above (W z k) (τ z k)) d (slice u z k i)

def lost (A : Batch m q d) (u : Test m q) (R : Nat) (z k : Nat) (i : Slot (q z)) :=
  fun t ↦ slice u z k i t ∧ ¬ ∃ w, (defects (A z k w i) k i t).card ≤ R

def loss (A : Batch m q d) (u : Test m q) (R : Nat) : PublicEvent m :=
  fun z k t ↦ ∃ i, lost A u R z k i t

def scale (m q : Nat → Nat) (d z : Nat) := (q z+1) * length (m z) (q z) d

theorem scale_poly (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (scale m q d) := (pq.add (PolyBound.const 1)).mul (length_poly pm pq d)

theorem small_losses (W : Law m) (u : Test m q) (R d : Nat) (τ : Nat → Nat → ℝ≥0∞) :
    ∃ A : Batch m q d, ∀ z k, (∀ i, ¬ Deep W u R d τ z k i) →
      (W z k).value (loss A u R z k) ≤ scale m q d z * τ z k := by
  have each (z k : Nat) (i : Slot (q z)) :
      ∃ B : Word (m z) (q z) d → Storage.Branch.ArrayAt (m z) (q z),
        ¬ Deep W u R d τ z k i →
          (W z k).value (Storage.Branch.rest (Storage.Branch.focus i) k R (slice u z k i) B) ≤
            length (m z) (q z) d * τ z k := by
    by_cases high : Deep W u R d τ z k i
    · exact ⟨fun _ _ _ _ ↦ false,fun no ↦ (no high).elim⟩
    obtain ⟨B,low⟩ := Storage.Branch.cover high
    exact ⟨B,fun _ ↦ low⟩
  choose B low using each
  let A : Batch m q d := fun z k w i ↦ B z k i w i
  refine ⟨A,fun z k stop ↦ ?_⟩
  have one (i : Slot (q z)) : (W z k).value (lost A u R z k i) ≤ length (m z) (q z) d * τ z k := by
    refine le_trans ((W z k).mono ?_) (low z k i (stop i))
    exact fun t h ↦ ⟨h.1,fun ⟨w,yes⟩ ↦ h.2 ⟨w,yes i rfl⟩⟩
  have bound := Storage.Branch.union_le (A := loss A u R z k) (lost A u R z k) (fun _ ↦ id) one
  simpa only [scale,Nat.cast_mul,mul_assoc,Slot,Fintype.card_fin] using bound

theorem sub (C : Covers D u) (A : Batch m q d) (pm : PolyBound m) (pq : PolyBound q) (R : Nat) :
    RealSub q (excluded (D.append (library A pm pq R))) (loss A u R) := by
  intro z k _ cap t run bad
  have log := run.log.toActual
  obtain ⟨yes,miss⟩ := bad
  rw [All] at miss
  push Not at miss
  obtain ⟨i,mark,no⟩ := miss
  have split := D.append_iff (library A pm pq R) (selector (q := q) m i) z k t
  simp only [Library.serves,at_selector] at split
  have notBoth := not_or.mp (mt split.mpr (not_exists.mpr no))
  exact ⟨i,⟨log,⟨yes,mark⟩,Classical.byContradiction fun small ↦ notBoth.1 (C cap log ⟨yes,mark⟩ small)⟩,
    fun few ↦ notBoth.2 (hit A pm pq cap log ⟨yes,mark⟩ few)⟩

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
