module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (Graded forced level want)
open Strata (above below debt)
open Exposure (fee)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {c u : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {A B : Seed m q h}
open Levels.Retention.Pairing (Matching Clear)
open TracePlan (Contains)

variable {M N : Profile m q} {L : Finset (Coord m q)} {G : Finset (Coord m q × Coord m q)}

def ceiling (h : Nat) (N : Profile m q) : Coord m q → Nat
  | .inl x => if N.initial x then h else 0
  | .inr j => N.keep j

def gap (h : Nat) (M N : Profile m q) (a c : Coord m q) :=
  ceiling h N c + 1 < level M a

theorem ceiling_ge (hh : 0 < h) (le : Contains N M) (c : Coord m q) :
    level M c ≤ ceiling h N c := by
  refine (Retention.level_le le c).trans ?_
  cases c with
  | inr _ => exact le_rfl
  | inl x =>
    cases e : N.initial x <;> simp [ceiling,level,e]
    exact hh

theorem gap_trans (hh : 0 < h) (le : Contains N M) {a y z : Coord m q}
    (ay : gap h M N a y) (yz : gap h M N y z) : gap h M N a z :=
  yz.trans ((ceiling_ge hh le y).trans_lt ((Nat.lt_succ_self _).trans ay))

theorem high_iff :
    c ∈ high hh i t (d+1) ↔ c ∈ touched i t.log ∧ d+1 < level (required hh i t) c := by
  cases c with
  | inr _ => exact mem_filter
  | inl x =>
    have le := LeafChoice.bit_bound ((required hh i t).initial x)
    have le' := le.trans (Nat.succ_le_succ (Nat.zero_le d))
    simp [high,base,level,le.not_gt,le'.not_gt]

theorem low_iff (cap : d ≤ h) :
    c ∈ low h k i t d ↔
      c ∈ touched i t.log ∧ ceiling h (Evidence.byLog q h k t).optimal c < d := by
  cases c with
  | inr _ => exact mem_filter
  | inl x =>
    cases e : (Evidence.byLog q h k t).optimal.initial x <;>
      cases d <;> simp [low,level,base,ceiling,e,cap.not_gt]

theorem together (hh : 0 < h) (cap : ∀ j, M.keep j ≤ h) (clear : Clear (gap h M N) L) :
    ∃ d < h, ∀ a ∈ L, level M a ≤ d+1 ∧ d ≤ ceiling h N a := by
  let f := fun c ↦ level M c - 1
  have bound : L.sup f ≤ h-1 := Finset.sup_le fun c _ ↦ Nat.sub_le_sub_right (by
    cases c with
    | inl _ => exact (LeafChoice.bit_bound _).trans hh
    | inr j => exact cap j) _
  refine ⟨L.sup f,bound.trans_lt (Nat.sub_lt hh Nat.one_pos),fun c mem ↦ ⟨?_,?_⟩⟩
  · exact Nat.sub_le_iff_le_add.mp (le_sup (f := f) mem)
  exact Finset.sup_le fun a ma ↦ Nat.sub_le_iff_le_add.mpr (le_of_not_gt (clear a ma c mem))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
