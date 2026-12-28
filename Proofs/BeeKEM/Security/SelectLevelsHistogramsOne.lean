module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsUniversal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense)
open LayerCuts (sampleSet)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {d r k B : Nat} {c : Seed m q h}

variable {α : Type} {F : α → Seed m q h}

theorem symAt_one : symAt 1 F ↔ LayerCuts.invariant F := by
  constructor
  · intro sym σ τ
    obtain ⟨f,inj,eq⟩ := sym (σ,τ)
    refine ⟨f,inj,?_,?_⟩
    · intro u x
      have same : (F (f u)).1 x = (F u).1 (σ x) := congrFun (congrArg Prod.fst (eq u)) x
      simp only [LayerCuts.namesOf,mem_filter,mem_univ,same]
    intro u j
    have same : min ((F (f u)).2 j).val 1 = min ((F u).2 (τ j)).val 1 :=
      congrArg Fin.val (congrFun (congrArg Prod.snd (eq u)) j)
    simp only [LayerCuts.rowsOf,mem_filter,mem_univ,true_and]
    omega
  intro inv g
  obtain ⟨f,inj,left,right⟩ := inv g.1 g.2
  refine ⟨f,inj,fun u ↦ Prod.ext (funext fun x ↦ ?_) (funext fun j ↦ Fin.ext ?_)⟩
  · have eq := left u x
    simp only [LayerCuts.namesOf,mem_filter,mem_univ,true_and] at eq
    exact Bool.eq_iff_iff.mpr eq
  have eq := right u j
  simp only [LayerCuts.rowsOf,mem_filter,mem_univ,true_and] at eq
  change min ((F (f u)).2 j).val 1 = min ((F u).2 (g.2 j)).val 1
  omega

theorem invariant_of_symAt (sym : symAt d F) (pos : 0 < d) : LayerCuts.invariant F :=
  symAt_one.mp (symAt_of_le sym pos)

theorem checked [Fintype α] [Nonempty α] (run : Replay.RealLog q hh k t)
    (screen : Screen.Accept k i.val t) (hit : Dense F B k 0 i t) :
    TracePlan.CheckedOld hh k i t := by
  have le : Fintype.card α ≤ B * (sampleSet F k i t).card := hit
  obtain ⟨u,mem⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le le))
  exact (run.checked screen).mp (TracePlan.full_of_valid ((LayerCuts.accepted_iff run).mp mem)
    (Replay.Mixed.deep i (F u)).ge)

theorem below_top (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    (Strata.above hh i t h).card ≤ 0 := by
  apply Nat.le_zero.mpr
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro j mem
  exact (TracePlan.required_cap hh i t j).not_gt (mem_filter.mp mem).2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms
