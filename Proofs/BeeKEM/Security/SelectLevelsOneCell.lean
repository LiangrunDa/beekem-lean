module

public import Proofs.BeeKEM.Security.SelectLevelsPrefixClockAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

open Spot (variation component Score Additive byLabel)
open Finset

abbrev Choice (G : Grouping m q) := ∀ z, Fin (G.size z)

variable (d : Target.Selectors m q) (G : Grouping m q) (p : PublicEvent m) (F : Score m)

def cell (u : Spot.Test m q) (j : Choice G) : Spot.Test m q :=
  byLabel d u G (fun z _ a ↦ decide (a = j z)) true

theorem event_cell (u : Spot.Test m q) (j : Choice G) (z k : Nat) :
    FinalTests.event (cell d G u j) z k = fun t ↦ FinalTests.event u z k t ∧ Spot.label d G z k t = j z := by
  funext t
  simp only [FinalTests.event,scored,cell,byLabel,Spot.testGroup_iff,decide_eq_true_eq,and_assoc]

theorem largest (s : Schedule q) :
    ∃ j : Choice G, ∀ z, variation d p G F z (s.win z) ≤
      G.size z * |component d p G F z (s.win z) (j z)| := by
  have bestAt (z : Nat) : ∃ r, ∀ a,
      |component d p G F z (s.win z) a| ≤ |component d p G F z (s.win z) r| := by
    let g : DAG := ⟨fun _ ↦ ∅,by simp,by simp⟩
    have : Nonempty (Fin (G.size z)) :=
      ⟨G.part z (s.win z) (d z).2.2.1 ⟨g,[],false,false⟩⟩
    obtain ⟨r,_,high⟩ := exists_max_image univ
      (fun a ↦ |component d p G F z (s.win z) a|) univ_nonempty
    exact ⟨r,fun a ↦ high a (mem_univ _)⟩
  choose j high using bestAt
  refine ⟨j,fun z ↦ ?_⟩
  unfold variation
  calc
    _ ≤ ∑ _a : Fin (G.size z), |component d p G F z (s.win z) (j z)| :=
      sum_le_sum fun a _ ↦ high z a
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def Each (d : Target.Selectors m q) (G : Grouping m q) (p : PublicEvent m) (F : Score m) :=
  ∀ (s : Schedule q) (j : Choice G),
    Negligible fun z ↦ ENNReal.ofReal |component d p G F z (s.win z) (j z)|

theorem sum_of_each (ok : Each d G p F) : WindowSmall q (variation d p G F) := by
  apply along
  intro s
  obtain ⟨j,bound⟩ := largest d G p F s
  apply ((ok s j).mul_poly G.poly).mono
  intro z
  have pos : 0 ≤ variation d p G F z (s.win z) :=
    sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [magnitude,abs_of_nonneg pos]
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal (bound z)

theorem from_each (add : ∀ z k, Additive (F z k)) (ok : Each d G p F) :
    WindowSmall q (fun z k ↦ F z k (p z k)) := by
  obtain ⟨ε,small,low⟩ := sum_of_each d G p F ok
  refine ⟨ε,small,fun z k pos cap ↦ le_trans ?_ (low z k pos cap)⟩
  apply ENNReal.ofReal_le_ofReal
  have eq : F z k (p z k) = ∑ j, component d p G F z k j := by
    simpa only [mem_univ,and_true,component] using
      (add z k).cells (p z k) (Spot.label d G z k) univ
  change |F z k (p z k)| ≤ _
  rw [eq]
  exact (abs_sum_le_sum_abs _ _).trans (le_abs_self _)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
