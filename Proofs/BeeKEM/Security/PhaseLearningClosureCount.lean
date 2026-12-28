module

public import Proofs.BeeKEM.Security.PhaseLearningClosureReason

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Labeling (Location)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k : Nat}

variable {α β : Type} {S : Labeling α m q B} {f : β → α}

theorem same_smallest (all : ∀ l, S.Marked l → (S.sample f).Marked l) :
    (S.sample f).smallest = S.smallest := by
  classical
  have eq (l) : (S.sample f).Marked l ↔ S.Marked l :=
    ⟨Labeling.Marked.of_sample, all l⟩
  refine congrArg₂ Online.mk ?_ ?_
  · funext i u
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact eq (.initial i u)
  funext i s xs
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact eq (.row i s xs)

variable {C : Plan m q B W} {x : Fin (t+1) → Trace m} {i : Fin (t+1)}

theorem lost_location (bad : ¬fitsSample C (omitAt i x) (x i)) :
    ∃ l, (data C x).Marked l ∧ ∀ j, Reason (data C x) j l → j = i := by
  by_cases keep : ∀ l, (data C x).Marked l → ((data C x).sample i.succAbove).Marked l
  · have eq : model C (omitAt i x) = model C x := same_smallest keep
    apply False.elim
    apply bad
    unfold fitsSample
    rw [eq]
    exact trained C x i
  push Not at keep
  obtain ⟨l,on,off⟩ := keep
  obtain ⟨l',need,only⟩ := exclusive on off
  refine ⟨l',need,fun j reason ↦ ?_⟩
  by_contra ne
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ne
  exact only b reason

theorem count {L : Nat} (key : Fin L → Location m q B)
    (listed : ∀ l, (data C x).Marked l → ∃ r, key r = l)
    (s : Finset (Fin (t+1))) (miss : ∀ i ∈ s, ¬ fitsSample C (omitAt i x) (x i)) :
    s.card ≤ L := by
  have choose_key (a : s) : ∃ r, (data C x).Marked (key r) ∧
      ∀ j, Reason (data C x) j (key r) → j = a.val := by
    obtain ⟨l,on,why⟩ := lost_location (miss a a.property)
    obtain ⟨r,rfl⟩ := listed l on
    exact ⟨r,on,why⟩
  choose code ok using choose_key
  have inj : Function.Injective code := by
    intro a b eq
    obtain ⟨j,jh⟩ := marked_iff.mp (ok a).1
    have ah := (ok a).2 j jh
    rw [eq] at jh
    exact Subtype.ext (ah.symm.trans ((ok b).2 j jh))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem limit (C : Plan m q B W) (t : Nat) :
    Limit Set.univ (fitsSample (t := t) C) (capacity m q B W) := by
  intro x s miss
  have size : Fintype.card (Labeling.Index m q B W) = capacity m q B W := by
    simp [Labeling.Index,capacity,User,Wide.Slot,Nat.mul_add]
  let e := Fintype.equivFinOfCardEq size
  let keys := Labeling.locations (Feature.book m q B W)
  refine count (C := C) (x := x) (keys ∘ e.symm) ?_ s (fun i hi ↦ (miss i hi).2)
  intro l h
  obtain ⟨j,eq⟩ := (C.field.listed x (C.group ∘ x) (Common.all m)).complete l h
  exact ⟨e j,by rw [Function.comp_apply,Equiv.symm_apply_apply]; exact eq⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure
