module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelRate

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

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

theorem envelope {I : Nat → Type} (nonempty : ∀ z, Nonempty (I z))
    (f : ∀ z, I z → ℝ≥0∞) (all : ∀ j : ∀ z, I z, Negligible (fun z ↦ f z (j z))) :
    Negligible (fun z ↦ ⨆ i, f z i) := by
  classical
  intro a
  have chooseBad (z : Nat) : ∃ i, (1 < (z : ℝ≥0∞)^a * ⨆ i, f z i) →
      1 < (z : ℝ≥0∞)^a * f z i := by
    rw [ENNReal.mul_iSup,lt_iSup_iff]
    by_cases bad : ∃ i, 1 < (z : ℝ≥0∞)^a * f z i
    · obtain ⟨i,hit⟩ := bad
      exact ⟨i,fun _ ↦ hit⟩
    exact ⟨Classical.choice (nonempty z),fun h ↦ (bad h).elim⟩
  choose j use using chooseBad
  obtain ⟨N,small⟩ := all j a
  exact ⟨N,fun z late ↦ le_of_not_gt fun bad ↦ (use z bad).not_ge (small z late)⟩

def Charged (q c : Nat) {n : Nat} (F : EndFilter.Test (User n)) :=
  ∀ t, t.log.length ≤ q+1 → ViewBound t.log (q+1) → (F t).steps ≤ c+1

abbrev Item (m q : Nat → Nat) (z k c l : Nat) :=
  {F : EndFilter.Test (User (m z)) // Charged (q z) c F ∧ Pays q z k l F}

theorem available (m q : Nat → Nat) (z k c l : Nat) : Nonempty (Item m q z k c l) :=
  ⟨⟨fun _ ↦ ⟨false,1⟩,fun _ _ _ ↦ Nat.succ_le_succ (Nat.zero_le _),
    fun _ _ ok ↦ (Bool.false_ne_true ok).elim⟩⟩

def picked {B : Nat → Nat} (pB : PolyBound B) (s : Schedule q)
    (i : ∀ z, Item m q z (s.win z) (B z) (L z)) : Spot.Test m q where
  run z _ := (i z).val
  cheap := ⟨_,pB.add (PolyBound.const 1),fun z _ _ ↦ (i z).property.1⟩

theorem picked_sound {B : Nat → Nat} (pB : PolyBound B) (s : Schedule q)
    (i : ∀ z, Item m q z (s.win z) (B z) (L z)) :
    Sound q s L (picked pB s i) :=
  fun z ↦ (i z).property.2

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
