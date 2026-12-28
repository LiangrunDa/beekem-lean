module

public import Proofs.BeeKEM.Security.SelectLevelsLeafDistance

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q}
    {t : Transcript (User m)} {k R : Nat} {a : Coord m q} {b : User m}

def initialCosts (E : Evidence m q h) (M : Profile m q) (i : Slot q) (t : Transcript (User m))
    (x : Bool) := (touched i t.log).toLeft.filter fun b ↦
  if x then E.initial b = false else M.initial b = true

def rowCosts (E : Evidence m q h) (M : Profile m q) (i : Slot q) (t : Transcript (User m))
    (y : Bool) := (touched i t.log).toRight.filter fun j ↦
  if y then E.row j = false ∨ 1 < M.keep j else 0 < M.keep j

theorem initial_charge (v : E.Valid M) (x : Bool) (b : User m) :
    x ≠ (M.initial b || (x && E.initial b)) ↔
    if x then E.initial b = false else M.initial b = true := by
  have ok := v.1 b
  cases x <;> cases e : E.initial b <;> cases d : M.initial b <;> simp_all

theorem row_charge (v : E.Valid M) (y : Bool) (j : Slot q) :
    y.toNat ≠ max (M.keep j) (y && E.row j).toNat ↔
    if y then E.row j = false ∨ 1 < M.keep j else 0 < M.keep j := by
  have ok := (v.2 j).1
  cases y <;> cases e : E.row j <;> simp [e] at ok ⊢
  omega

theorem left_edits (hh : 0 < h) (v : E.Valid M) (x y : Bool) :
    (edits i t (seed hh (uniform m q x y)) (extend E (uniform m q x y) M)).toLeft =
    initialCosts E M i t x := by
  ext b
  simp only [initialCosts,mem_filter,mem_toLeft,edits,Biased.used,different,seed,extend,
    uniform,decide_eq_true_eq,initial_charge v]

theorem right_edits (hh : 0 < h) (v : E.Valid M) (x y : Bool) :
    (edits i t (seed hh (uniform m q x y)) (extend E (uniform m q x y) M)).toRight =
    rowCosts E M i t y := by
  ext j
  simp only [rowCosts,mem_filter,mem_toRight,edits,Biased.used,different,seed,extend,
    uniform,decide_eq_true_eq,row_charge v]

theorem split_cost (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (x y : Bool) :
    cost hh (uniform m q x y) k i t =
    (initialCosts (Evidence.byLog q h k t) (required hh i t) i t x).card +
    (rowCosts (Evidence.byLog q h k t) (required hh i t) i t y).card := by
  have v := mandatory_valid hh top
  unfold cost
  rw [← card_toLeft_add_card_toRight,left_edits hh v,right_edits hh v]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice
