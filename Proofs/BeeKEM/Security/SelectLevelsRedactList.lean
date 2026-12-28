module

public import Proofs.BeeKEM.Security.SelectLevelsVeilPrivate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

section Lists

variable {X Y : Type} (fill : Y) (i : Nat) (l : List (X × Y))

def cover : List (X × Y) := l.take i ++ (l.drop i).map (fun t ↦ (t.1,fill))

theorem keys : (cover fill i l).map Prod.fst = l.map Prod.fst := by
  rw [cover,List.map_append,List.map_map]
  exact (List.map_append.symm.trans (congrArg (List.map Prod.fst) (List.take_append_drop i l)))

theorem size : (cover fill i l).length = l.length := by
  simpa only [List.length_map] using congrArg List.length (keys fill i l)

theorem finished (le : l.length ≤ i) : cover fill i l = l := by
  rw [cover,List.take_of_length_le le,List.drop_eq_nil_of_le le,List.map_nil,List.append_nil]

theorem single (lt : i < l.length) :
    ∃ (before after : List (X × Y)), before.length = i ∧
      cover fill i l = before ++ (l[i].1,fill) :: after ∧
      cover fill (i+1) l = before ++ l[i] :: after := by
  refine ⟨l.take i,(l.drop (i+1)).map (fun t ↦ (t.1,fill)),?_,?_,?_⟩
  · rw [List.length_take,min_eq_left lt.le]
  · rw [cover,List.drop_eq_getElem_cons lt,List.map_cons]
  · rw [cover,List.take_succ_eq_append_getElem lt,List.append_assoc,List.singleton_append]

def restore (fill : Y) (k : Nat) (ks : List X) (pairs : List (X × Y)) :=
  let front := pairs.take k
  front ++ (ks.drop front.length).map (fun x ↦ (x,fill))

theorem restored (bound : l.length ≤ k) :
    restore fill k (l.map Prod.fst) (l.take i) = cover fill i l := by
  unfold restore
  rw [List.take_of_length_le (show (l.take i).length ≤ k by
    rw [List.length_take]; exact (min_le_right _ _).trans bound)]
  dsimp only
  by_cases le : i ≤ l.length
  · rw [List.length_take,min_eq_left le,← List.map_drop,List.map_map]
    rfl
  rw [finished _ _ _ (lt_of_not_ge le).le,List.take_of_length_le (lt_of_not_ge le).le,
    List.drop_eq_nil_of_le (by simp),List.map_nil,List.append_nil]

end Lists

variable (fill : P.SK) (p : Veil.Plan U)

def deliver (d : Nat) : Request U → Response U P n → Response U P n
  | .compromise x, .inl (.snapshot s) =>
    .inl (.snapshot {s with held := cover fill (p d x).value s.held})
  | _, y => y

def adapt (d : Nat) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ adapt (d+1) (next (deliver fill p d r y))

def player (A : Veil.Player U P n) : Veil.Player U P n := fun y ↦ adapt fill p 0 (A y)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
