module

public import Proofs.BeeKEM.Security.SelectLevelsSharedMask

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

def Conflict (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (l : Nat)
    (r : Transcript (User m)) :=
  ¬Disjoint (demand hh i t) (revealed q l r) ∨
    ∃ j < i, IsUpdate t.log (j.val+1) ∧ IsUpdate r.log (j.val+1) ∧
      Cone.stamp (j.val+1) t ≠ Cone.stamp (j.val+1) r ∧ heightAt hh i t j ≠ heightAt hh i r j

theorem Accepts.compatible {D : Template m q} (a : Accepts hh k i t D)
    (b : Accepts hh l i r D) : ¬Conflict hh i t l r := by
  rintro (no|⟨j,lt,ht,hr,one,two⟩)
  · exact no (Disjoint.mono_left a.2.1 b.2.2)
  have yes := a.1 j lt ht
  have ok := b.1 j lt hr
  cases eq : D.1 j <;> rw [eq] at yes ok
  · exact one (yes.trans ok.symm)
  exact two (yes.trans ok.symm)

theorem pair_iff :
    (∃ D : Template m q, ∀ k t, p k t → Accepts hh k i t D) ↔
    ∀ k t, p k t → ∀ l r, p l r → ¬Conflict hh i t l r := by
  refine ⟨fun ⟨_,all⟩ k t ht l r hr ↦ (all k t ht).compatible (all l r hr),fun no ↦ ?_⟩
  refine template_iff.mpr ⟨?_,fun k t ht l r hr ↦ by
    by_contra bad
    exact no k t ht l r hr (.inl bad)⟩
  intro k t ht l r hr j lt up hit
  by_contra! diff
  exact no k t ht l r hr (.inr ⟨j,lt,up,hit,diff⟩)

open Concentration

variable {I : Type} {μ : Weights (Transcript (User m))}
    {f : Transcript (User m) → I} {U : Transcript (User m) → Prop} {u δ : ℝ≥0∞}

def pair (hh : 0 < h) (k : Nat) (i : Slot q) (U : Transcript (User m) → Prop)
    (f : Transcript (User m) → I) (t r : Transcript (User m)) :=
  U t ∧ U r ∧ f t = f r ∧ Conflict hh i t k r

def miss (hh : 0 < h) (k : Nat) (i : Slot q) (U : Transcript (User m) → Prop)
    (f : Transcript (User m) → I) (C : I → Template m q) (t : Transcript (User m)) :=
  U t ∧ ¬Accepts hh k i t (C (f t))

theorem failure (C : I → Template m q) (bad : pair hh k i U f t r) :
    miss hh k i U f C t ∨ miss hh k i U f C r := by
  obtain ⟨ht,hr,eq,no⟩ := bad
  by_cases a : Accepts hh k i t (C (f t))
  · rw [eq] at a
    exact .inr ⟨hr,fun b ↦ a.compatible b no⟩
  exact .inl ⟨ht,a⟩

theorem pressure_le (C : I → Template m q) :
    Couple.pressure μ (pair hh k i U f) ≤ 2 * μ.value (miss hh k i U f C) :=
  Couple.pressure_le.mpr (Couple.Bound.failure μ fun _ _ ↦ failure C)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
