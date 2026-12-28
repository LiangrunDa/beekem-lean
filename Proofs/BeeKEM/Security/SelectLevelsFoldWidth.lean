module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDirect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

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

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)

def width (q : Nat → Nat) (z : Nat) := 2^(q z-1)

theorem width_iff : PolyBound (width q) ↔
    ∃ a n, ∀ z ≥ n, q z-1 ≤ Nat.log 2 (z^a) := by
  constructor
  · rintro ⟨a,n,le⟩
    exact ⟨a,n,fun z hz ↦ Nat.le_log_of_pow_le (by decide) (le z hz)⟩
  rintro ⟨a,n,le⟩
  refine ⟨a,max 1 n,fun z hz ↦ ?_⟩
  obtain ⟨pos,large⟩ := max_le_iff.mp hz
  exact (Nat.pow_le_pow_right (by decide) (le z large)).trans
    (Nat.pow_log_le_self _ (pow_ne_zero _ (Nat.ne_of_gt pos)))

theorem width_poly (size : PolyBound (width q)) : PolyBound q := by
  obtain ⟨a,n,le⟩ := size
  refine ⟨a,n,fun z hz ↦ le_trans ?_ (le z hz)⟩
  unfold width
  have grow := Nat.lt_two_pow_self (n := q z-1)
  omega

def clear (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t →
    TracePlan.InitialClear k (d z).2.2.1 t ∧
    TracePlan.ExtraClear (Varying.positive q z) k (d z).2.2.1 t

theorem clear_sub (d : Target.Selectors m q) : RealSub q (clear d) (safe d (width q)) := by
  intro z k _ _ t run ok hit
  have full := (run.full_roster hit).mpr (ok hit)
  exact ⟨full,Cuts.price_bound run hit full⟩

theorem width_exact (d : Target.Selectors m q) : RealIff q (rest d (width q)) (overdue d) := by
  intro z k pos _ t run
  rw [rest,light,overdue_iff d pos run]
  exact and_congr_right fun hit ↦ not_congr
    ⟨And.left,fun full ↦ ⟨full,Cuts.price_bound run hit full⟩⟩

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
