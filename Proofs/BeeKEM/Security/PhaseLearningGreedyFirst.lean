module

public import Proofs.BeeKEM.Security.PhaseLearningGreedySupport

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

def Serves (F : Feature m q W) (k : Nat) (D : Online m q B) (i : Fin B)
    (u : Trace m) : Prop :=
  ValidMask (Common.all m) k u ((D.planWith F.cut).selected i u)

def First (F : Feature m q W) (k : Nat) (v : Fin n → Trace m) (c : Fin n → Fin B) :
    Prop :=
  ∀ D, (F.data v c (Common.all m)).Covers D k → ∀ a j, Serves F k D j (v a) → c a ≤ j

theorem pick_le (pos : 0 < B) (ok : Fits F k Y (Fin.cons i c)) :
    pick F pos k Y c ≤ i := by
  have hi : test F k Y c i = true := (Labeling.check_iff _ _).mpr ok
  unfold pick
  cases h : (List.finRange B).find? (test F k Y c) with
  | none => exact (List.find?_eq_none.mp h i (List.mem_finRange i) hi).elim
  | some x =>
    obtain ⟨_,r,hr,rfl,lower⟩ := List.find?_eq_some_iff_getElem.mp h
    simp only [Option.getD_some,List.getElem_finRange,Fin.le_def,Fin.val_cast]
    by_contra! less
    have no := lower i.val less
    rw [List.getElem_finRange] at no
    change (!test F k Y c i) = true at no
    rw [hi] at no
    contradiction

theorem fits_cons {D : Online m q B}
    (ok : (F.data (Y ∘ Fin.succ) c (Common.all m)).Covers D k)
    (first : Serves F k D i (Y 0)) : Fits F k Y (Fin.cons i c) := by
  apply Labeling.Covers.clear (D := D)
  intro a
  change Serves F k D ((Fin.cons i c : Fin (n+1) → Fin B) a) (Y a)
  cases a using Fin.cases with
  | zero => exact first
  | succ j =>
    rw [Fin.cons_succ]
    exact ok j

theorem label_first (F : Feature m q W) (pos : 0 < B) (k : Nat)
    (v : Fin n → Trace m) : First F k v (label F pos k n v) := by
  induction n with
  | zero => exact fun _ _ i ↦ Fin.elim0 i
  | succ n ih =>
    rw [label]
    let c := label F pos k n (v ∘ Fin.succ)
    intro D ok a j pass
    have tail : (F.data (v ∘ Fin.succ) c (Common.all m)).Covers D k := by
      intro x
      have h := ok x.succ
      change Serves F k D ((Fin.cons (pick F pos k v c) c : Fin (n+1) → Fin B) x.succ) (v x.succ) at h
      rw [Fin.cons_succ] at h
      exact h
    cases a using Fin.cases with
    | zero => exact pick_le pos (fits_cons tail pass)
    | succ i =>
      rw [Fin.cons_succ]
      exact ih (v ∘ Fin.succ) D tail i j pass

def Easier (F : Feature m q W) (k B : Nat) (u v : Trace m) : Prop :=
  ∀ D : Online m q B, ∀ i, Serves F k D i v → Serves F k D i u

theorem First.le (first : First F k v c) (ok : Fits F k v c)
    {a b : Fin n} (h : Easier F k B (v a) (v b)) : c a ≤ c b :=
  first _ (Labeling.Clear.covers ok) a (c b) (h _ _ (Labeling.Clear.covers ok b))

theorem First.same (first : First F k v c) (ok : Fits F k v c)
    {a b : Fin n} (h : v a = v b) : c a = c b := by
  apply le_antisymm <;> apply first.le ok <;> rw [h] <;> exact fun _ _ ↦ id

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy
