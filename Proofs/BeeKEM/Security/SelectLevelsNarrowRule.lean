module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowCall

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Redact (cover restore)

section Lists
variable {X Y : Type} (fill : Y) (l : List (X × Y)) (b : Nat)

theorem cover_min (le : l.length ≤ k) :
    cover fill (min b k) l = cover fill b l := by
  rcases le_total b k with small|big
  · rw [min_eq_left small]
  rw [min_eq_right big,Redact.finished _ _ _ le,Redact.finished _ _ _ (le.trans big)]

theorem restore_hidden (le : l.length ≤ k) :
    restore fill k (l.map Prod.fst) (cover fill 0 (l.take b)) = cover fill 0 l := by
  have len := (show (l.take b).length ≤ l.length by simp).trans le
  rw [restore,List.take_of_length_le ((Redact.size fill 0 _).trans_le len)]
  dsimp only
  rw [Redact.size,← List.map_drop]
  have drop : l.drop (l.take b).length = l.drop b := by
    rw [List.length_take]
    rcases le_total b l.length with small|big
    · rw [min_eq_left small]
    rw [min_eq_right big,List.drop_eq_nil_of_le le_rfl,List.drop_eq_nil_of_le big]
  simp only [cover,List.take_zero,List.drop_zero,List.nil_append,drop,List.map_map,
    Function.comp_def,← List.map_append,List.take_append_drop]

end Lists

variable (fill : P.SK) (c b : Nat)

def width (v : Observe.State U) (x : U) (s : Snapshot U P) :=
  if min b s.held.length ≤ LateKeys.rotations v.log s.seen x c then b else 0

def deliver (v : Observe.State U) : Request U → Response U P n → Response U P n
  | .compromise x, .inl (.snapshot z) =>
    .inl (.snapshot {z with held := cover fill (width c b v x z) z.held})
  | _, y => y

def adapt (v : Observe.State U) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop t => .stop t
  | .ask r next => .ask r (fun y ↦ adapt (Observe.step v r).value (next (deliver fill c b v r y)))

def player (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ adapt fill c b Observe.start (A y)

theorem record_trim (v : Observe.State U) (g : Veil.Cache U P) (r : Request U)
    (y : Response U P n) (d : Nat) :
    Veil.record g r (LateKeys.bySize fill c v r (Veil.trim (top U b) d r y)) = Veil.record g r y := by
  cases r with
  | compromise x =>
    rcases y with y|_
    · cases y with
      | snapshot z =>
        rw [Veil.trim,LateKeys.bySize]
        split <;> cases g <;> rfl
      | _ => rfl
    · rfl
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow
