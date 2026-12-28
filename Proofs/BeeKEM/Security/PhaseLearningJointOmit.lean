module

public import Proofs.BeeKEM.Security.PhaseLearningJointPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Labeling (Location)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k n : Nat}
open Teach.Closure (selectMask data model fitsSample)

open Teach.Closure (Reason marked_iff same_smallest exclusive trained)

def source (r : Fin (t*2)) : Fin t := (finProdFinEquiv.symm r : Fin t × Fin 2).1

def skip (i : Fin (t+1)) (r : Fin (t*2)) : Fin ((t+1)*2) :=
  let a : Fin t × Fin 2 := finProdFinEquiv.symm r
  finProdFinEquiv (i.succAbove a.1,a.2)

theorem from_skip {i : Fin (t+1)} {r : Fin ((t+1)*2)} (ne : source r ≠ i) :
    ∃ j, skip i j = r := by
  let p : Fin (t+1) × Fin 2 := finProdFinEquiv.symm r
  obtain ⟨j,eq⟩ := Fin.exists_succAbove_eq ne
  refine ⟨finProdFinEquiv (j,p.2),?_⟩
  simp only [skip,Equiv.symm_apply_apply,eq,source,p,Prod.mk.eta,Equiv.apply_symm_apply]

theorem skip_combine (k : Nat) (x : Fin (t+1) → Pair m) (i : Fin (t+1)) :
    combine k (omitAt i x) = combine k x ∘ skip i := by
  funext j
  simp only [combine,omitAt,Function.comp_apply,skip,Equiv.symm_apply_apply]

def fitsPair (C : Teach.Plan m q B W) (k : Nat) (Y : Fin t → Pair m) (v : Pair m) : Prop :=
  ∀ b, fitsSample C (combine k Y) (screen k (v b))

variable {C : Teach.Plan m q B W} {x : Fin (t+1) → Pair m} {i : Fin (t+1)}

theorem unique_reason (bad : ¬fitsPair C k (omitAt i x) (x i)) :
    ∃ l, (data C (combine k x)).Marked l ∧
      ∀ j, Reason (data C (combine k x)) j l → source j = i := by
  let S := data C (combine k x)
  by_cases keep : ∀ l, S.Marked l → (S.sample (skip i)).Marked l
  · have eq : model C (combine k (omitAt i x)) = model C (combine k x) := by
      rw [skip_combine]
      exact same_smallest keep
    apply False.elim
    apply bad
    intro b
    obtain ⟨r,hit⟩ := pair_mem k x i b
    unfold fitsSample
    rw [eq,← hit]
    exact trained C (combine k x) r
  push Not at keep
  obtain ⟨l,on,off⟩ := keep
  obtain ⟨l',need,only⟩ := exclusive on off
  refine ⟨l',need,fun j reason ↦ ?_⟩
  by_contra ne
  obtain ⟨b,rfl⟩ := from_skip ne
  exact only b reason

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
