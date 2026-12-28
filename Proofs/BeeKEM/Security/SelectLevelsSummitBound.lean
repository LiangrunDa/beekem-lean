module

public import Proofs.BeeKEM.Security.SelectLevelsVetoAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

def item : Query U → Nat
  | .challenge _ _ i => i
  | _ => 0

def top : List (Query U) → Nat
  | [] => 1
  | r :: l => max (item r) (top l)

omit [DecidableEq U] in
theorem positive (l : List (Query U)) : 1 ≤ top l := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih => exact ih.trans (le_max_right _ _)

omit [DecidableEq U] in
theorem top_le (l : List (Query U)) (pos : 1 ≤ c) :
    top l ≤ c ↔ ∀ x d i, Query.challenge x d i ∈ l → i ≤ c := by
  induction l with
  | nil => simp [top,pos]
  | cons r l ih =>
    rw [top,max_le_iff,ih]
    constructor
    · rintro ⟨one,many⟩ x d i mem
      rcases List.mem_cons.mp mem with rfl|inTail
      · exact one
      exact many x d i inTail
    intro all
    refine ⟨?_,fun x d i mem ↦ all x d i (List.mem_cons_of_mem _ mem)⟩
    cases r with
    | challenge => exact all _ _ _ List.mem_cons_self
    | _ => exact Nat.zero_le _

theorem op_le {s : Syntax.State U} (sized : Target.Sizes s j) (x : U) (d : Nat) :
    (Syntax.step s (.challenge x d)).op ≤ j := by
  cases s with
  | none => exact Nat.zero_le _
  | some g =>
    change (g.index x d).getD 0 ≤ j
    cases eq : g.index x d with
    | none => exact Nat.zero_le _
    | some i =>
      rw [Public.Group.index] at eq
      split at eq
      · have mem := List.mem_of_getElem? eq
        simp only [Public.Group.sent,List.mem_reverse,Finset.mem_sort,Finset.mem_filter] at mem
        exact (sized.span i mem.1).2
      contradiction

theorem bound {s : Syntax.State U} {a : Strategy U Y}
    (sized : Target.Sizes s j) (lim : a.Within d) (le : j+d ≤ c) :
    LateKeys.Bound c s a := by
  induction a generalizing s j d with
  | stop => trivial
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [LateKeys.Bound]
      refine ⟨?_,fun y ↦ ih y (sized.step r) (lim y) (by omega)⟩
      rintro x e rfl
      exact (op_le sized x e).trans (by omega)

theorem ceiling {A : Game.Player U Y} (lim : Game.QueryBound A q) :
    LateKeys.Ceiling q A :=
  fun y ↦ bound Target.empty (lim y) (Nat.zero_add q).le

theorem upper (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) {A : Veil.Player U P n}
    (lim : Game.QueryBound A (q+1)) :
    top ((D.derived f).game.run A k w ω).log ≤ q+1 :=
  (top_le _ (Nat.succ_pos q)).mpr (LateKeys.Ceiling.actual D f k ω w (ceiling lim))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
