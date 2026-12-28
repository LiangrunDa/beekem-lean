module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileRoof

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Quantile

open scoped Classical

variable {X : Type} {D : Finset X} {F : X → Profile m q}

def order : Coord m q → Nat
  | .inl _ => 0
  | .inr j => j.val+1

theorem limit_le (E : Evidence m q h)
    (same : ∀ a, order a < j.val+1 → level M a = level N a) :
    E.limit j M ≤ E.limit j N := by
  refine Evidence.le_limit ((E.limit_ok j M).2.mono le_rfl ⟨?_,?_⟩ le_rfl) (E.limit_ok j M).1
  · intro x yes
    have eq : (M.initial x).toNat = (N.initial x).toNat := same (.inl x) (Nat.succ_pos _)
    cases hn : N.initial x
    · simp [yes,hn] at eq
    rfl
  intro a prev
  have eq : M.keep a = N.keep a := same (.inr a) (Nat.succ_lt_succ prev)
  rw [eq]
  exact min_le_left ..

theorem roof_eq (E : Evidence m q h)
    (same : ∀ b, order b < order a → level M b = level N b) :
    level (roof E M) a = level (roof E N) a := by
  cases a with
  | inl _ => rfl
  | inr j =>
    exact le_antisymm (limit_le E same) (limit_le E fun b hb ↦ (same b hb).symm)

variable {α : Type}

def Separate (F : (Coord m q → α) → Profile m q) :=
  ∀ a b, a ≠ b → ∀ u v, level (F (Function.update u b v)) a = level (F u) a

variable [Fintype α] {F : (Coord m q → α) → Profile m q} {D : Finset (Coord m q → α)}

theorem past (E : Evidence m q h) (sep : Separate F)
    {b : Coord m q} (le : order a ≤ order b) (u : Coord m q → α) (v : α) :
    Function.update u b v ∈ gate E D F a ↔ u ∈ gate E D F a := by
  rw [mem_gate,mem_gate,roof_eq (M := F (Function.update u b v)) (N := F u) E
    (fun j lt ↦ sep j b (fun eq ↦ (lt.trans_le le).ne (congrArg order eq)) u v)]

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
