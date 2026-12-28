module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveBox

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Concentration
open Replay.Mixed (Seed encode)

variable {Ω : Type} {k B L t : Nat} {i : Slot q} {hh : 0 < h}
    {v : Bool → Ω → Transcript (User m)} {p : Transcript (User m) → Prop}

abbrev trials (m q h B L : Nat) := size (2*B) (width m q h L)

def accepted (v : Bool → Ω → Transcript (User m)) (n k h : Nat) (i : Slot q)
    (p : Transcript (User m) → Prop) (B L : Nat) : Set (Fin (trials m q h B L) → Ω) :=
  {x | ∃ J : Finset (Fin (trials m q h B L)), J.card ≤ width m q h L + 1 ∧
    Interleave.Coloring h i (sample v n k p x J) (Fin L) (Interleave.amount h i i.val)}

theorem accepted_eq (ok : Legal hh k i p) (v : Bool → Ω → Transcript (User m)) (n B L : Nat) :
    accepted v n k h i p B L =
      any (failures (L := L) (h := h) v n k i p) (2*B) (width m q h L) := by
  ext x
  rw [any,Set.mem_iUnion,keep_iff]
  refine exists_congr fun J ↦ and_congr Iff.rfl ?_
  exact (Interleave.coloring_iff (real ok v n x J)).symm

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (meas : ∀ b (u : Transcript (User m) → Prop), MeasurableSet {w | u (v b w)})

noncomputable def rate (μ : Measure Ω) (v : Bool → Ω → Transcript (User m)) (n k h : Nat)
    (i : Slot q) (p : Transcript (User m) → Prop) (B L : Nat) :=
  (draws μ (trials m q h B L)).real (accepted v n k h i p B L)

include meas

theorem measurable_accepted (ok : Legal hh k i p) (n B L : Nat) :
    MeasurableSet (accepted v n k h i p B L) := by
  rw [accepted_eq ok]
  exact meas_any (fun _ ↦ measurable_either meas _ _) _ _

theorem sampling (ok : Legal hh k i p) (high : 1/2 < rate μ v n k h i p B L) :
    ∃ D : Book m q h L, (B : ℝ≥0∞) * (both μ v meas n).value (missed k i p D) ≤ 1 := by
  rw [rate,accepted_eq ok] at high
  obtain ⟨D,yes⟩ := good (μ := μ) (events := failures v n k i p)
    (fun _ ↦ measurable_either meas _ _) (card_book m q h L) high
  exact ⟨D,real_large meas yes⟩

theorem training (ok : Legal hh k i p) (D : Book m q h L)
    (small : (32:ℝ≥0∞) * B * (both μ v meas n).value (missed k i p D) ≤ 1) :
    3/4 ≤ rate μ v n k h i p B L := by
  rw [rate,accepted_eq ok]
  exact lower (events := failures v n k i p) (fun _ ↦ measurable_either meas _ _) _ D (real_small meas small)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical
