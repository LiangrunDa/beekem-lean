module

public import Proofs.BeeKEM.Security.PhaseLearningBatchShare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

open Greedy (Serves Fits allowed)

variable {F : Feature m q W} {pool : Set (Trace m)} {α : Type}
    {v : α → Trace m} {c : α → Fin B}

def PairwiseOK (F : Feature m q W) (k : Nat) (v : α → Trace m)
    (c : α → Fin B) : Prop := ∀ a b, c a = c b → Share F k (v a) (v b)

theorem pairs_of_clear (ok : (F.data v c (Common.all m)).Clear k) :
    PairwiseOK F k v c := by
  intro a b same
  have l : Serves F k _ (c a) (v a) := ok.covers a
  rw [same] at l
  exact share_of_serves l (ok.covers b)

theorem Helly.clear_iff (h : Helly F k pool) (inside : ∀ a, v a ∈ pool) :
    (F.data v c (Common.all m)).Clear k ↔ PairwiseOK F k v c := by
  refine ⟨pairs_of_clear,?_⟩
  intro pairs
  let s (i : Fin B) := {x | ∃ a, v a = x ∧ c a = i}
  have serve (i) : ∃ D : Online m q 1, ∀ x ∈ s i, Serves F k D 0 x := by
    apply h
    · rintro _ ⟨a,rfl,_⟩
      exact inside a
    · rintro _ ⟨a,rfl,ha⟩ _ ⟨b,rfl,hb⟩
      exact pairs a b (ha.trans hb.symm)
  choose D cover using serve
  let T : Online m q B := ⟨fun i ↦ (D i).initial 0, fun i ↦ (D i).read 0⟩
  exact Labeling.Covers.clear (D := T) fun a ↦ cover (c a) _ ⟨a,rfl,rfl⟩

theorem Helly.fits_iff {v : Fin n → Trace m} {c : Fin n → Fin B}
    (h : Helly F k pool) (inside : ∀ a, v a ∈ pool) :
    Greedy.Fits F k v c ↔ ∀ a b, edge F k (v a) (v b) = true → c a ≠ c b := by
  rw [Greedy.Fits,h.clear_iff inside]
  constructor
  · exact fun ok a b bad same ↦ (edge_true.mp bad) (ok a b same)
  · exact fun ok a b same ↦ by_contra fun miss ↦ ok a b (edge_true.mpr miss) same

def Checks (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ n ≤ q+3, ∀ u : Fin n → Trace m, (∀ i, u i ∈ pool) →
    (∀ a b, edge F k (u a) (u b) = false) →
      (F.data u (fun _ ↦ (0 : Fin 1)) (Common.all m)).check k = true

theorem helly_iff_checks : Helly F k pool ↔ Checks F k pool := by
  constructor
  · intro ok n _ u valid pairs
    exact (Labeling.check_iff _ _).mpr ((ok.clear_iff valid).mpr
      fun a b _ ↦ edge_false.mp (pairs a b))
  intro localChecks s sub pair
  let S := Joint.cohort F s
  have clear : S.Clear k := by
    apply Labeling.clear_iff_local.mpr
    intro n small f _ _
    exact localChecks n small (Subtype.val ∘ f) (fun a ↦ sub (f a).2)
      (fun a b ↦ edge_false.mpr (pair _ (f a).2 _ (f b).2))
  exact ⟨_,fun x hx ↦ clear.covers ⟨x,hx⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
