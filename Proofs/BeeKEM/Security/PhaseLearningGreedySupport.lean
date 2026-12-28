module

public import Proofs.BeeKEM.Security.PhaseLearningGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable {F : Feature m q W} {pool : Set (Trace m)}
    {v : Fin n → Trace m} {c : Fin n → Fin B}
    {Y : Fin (n+1) → Trace m} {i : Fin B}

theorem Fits.sample (ok : Fits F k v c) (f : Fin t → Fin n) :
    Fits F k (v ∘ f) (c ∘ f) := Labeling.Clear.sample ok f

theorem Fits.subset {u : Fin t → Trace m} {d : Fin t → Fin B}
    (ok : Fits F k v c) (sub : ∀ j, ∃ a, u j = v a ∧ d j = c a) :
    Fits F k u d := by
  choose f eq₁ eq₂ using sub
  rw [show u = v ∘ f from funext eq₁,show d = c ∘ f from funext eq₂]
  exact ok.sample f

def Refuses (F : Feature m q W) (k : Nat) (n : Nat)
    (Y : Fin (n+1) → Trace m) (c : Fin n → Fin B) (i : Fin B) (s : Finset (Fin n)) : Prop :=
  ∀ (t : Nat) (u : Fin (t+1) → Trace m) (d : Fin t → Fin B), u 0 = Y 0 →
    (∀ j ∈ s, ∃ a, u a.succ = Y j.succ ∧ d a = c j) → ¬Fits F k u (Fin.cons i d)

theorem obstruction (ok : Fits F k (Y ∘ Fin.succ) c)
    (bad : ¬Fits F k Y (Fin.cons i c)) :
    ∃ s : Finset (Fin n), s.card ≤ q+2 ∧ (∀ j ∈ s, c j = i) ∧ Refuses F k n Y c i s := by
  classical
  let S := F.data Y (Fin.cons i c) (Common.all m)
  have no : ¬S.LocalChecks k := fun h ↦ bad (Labeling.clear_iff_local.mpr h)
  unfold Labeling.LocalChecks at no
  push Not at no
  obtain ⟨l,small,f,g,group,no⟩ := no
  have impossible : ¬ Fits F k (Y ∘ f) (Fin.cons i c ∘ f) := by
    intro clear
    exact no ((Labeling.check_iff _ _).mpr clear)
  have hit : ∃ a, f a = 0 := by
    by_contra! miss
    apply impossible
    apply ok.subset
    intro a
    simp only [Function.comp_apply]
    generalize eq : f a = x
    cases x using Fin.cases with
    | zero => exact False.elim (miss _ eq)
    | succ j => exact ⟨j,rfl,Fin.cons_succ _ _ _⟩
  obtain ⟨j,eq⟩ := hit
  have gi : i = g := by simpa [eq,S,Feature.data] using group j
  subst g
  let s := Finset.univ.filter fun r : Fin n ↦ ∃ a, f a = r.succ
  have size : s.card ≤ q+2 := by
    let L := (Finset.univ.image f).erase 0
    have upper : L.card < (Finset.univ.image f).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq⟩)
    have le : (Finset.univ.image f).card ≤ l :=
      Finset.card_image_le.trans_eq (by simp)
    have sub : s.card ≤ L.card := by
      refine Finset.card_le_card_of_injOn Fin.succ ?_ (Fin.succ_injective _).injOn
      intro a ha
      obtain ⟨b,eb⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _,Finset.mem_image.mpr
        ⟨b,Finset.mem_univ _,eb⟩⟩
    omega
  refine ⟨s,size,?_,?_⟩
  · intro a ha
    obtain ⟨b,eb⟩ := (Finset.mem_filter.mp ha).2
    simpa [S,Feature.data,eb] using group b
  intro r u d first sub fits
  apply impossible
  apply fits.subset
  intro b
  simp only [Function.comp_apply]
  generalize eb : f b = x
  cases x using Fin.cases with
  | zero => exact ⟨0,first.symm,rfl⟩
  | succ a =>
    obtain ⟨j,ev,eg⟩ := sub a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,eb⟩)
    exact ⟨j.succ,ev.symm,by simp only [Fin.cons_succ,eg]⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy
