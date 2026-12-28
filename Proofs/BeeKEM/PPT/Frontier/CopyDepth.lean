module

public import Proofs.BeeKEM.PPT.Frontier.CopyBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open IdealSecret SingleChallenge

section

variable {P : Suite} {U : Type} [DecidableEq U] {n k : Nat}

private theorem tree_positive {g : Public.Group U P} {x : U}
    (mem : ((g.tree x).key x).isSome = true) : 0 < (g.tree x).depth := by
  have space : (g.tree x).space = true := materialize_space _ _
  revert mem space
  cases g.tree x <;> simp [Tree.key,Tree.space,Tree.depth]

private theorem roots_positive {I : Public.Inputs U P} {s : Public.State U P}
    {a : Strategy U (Controller.Reply n (Reply U P))} {roots : Public.Root U P → Prop}
    {give : U → P.PK → Prop} (many : I.FollowsOpen k roots give s a) :
    I.FollowsOpen k (fun p ↦ roots p ∧ 0 < p.tree.depth) give s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r _ ih =>
    refine ⟨?_,fun y ↦ ih y (many.2 y)⟩
    have ok := many.1
    cases r with
    | update u =>
      cases hg : s.1 with
      | none => trivial
      | some g =>
        rw [hg] at ok
        exact fun hit ↦ ⟨ok hit,tree_positive hit⟩
    | compromise => exact ok
    | _ => cases s.1 <;> trivial

end

theorem mapped_grid_eq {P : Suite} {M Q H N : Nat} {K : Keys P} {w : Draw P M Q H}
    (R : Levels.Profile M Q) (hh : 0 < H) (e : P.SK ↪ Bits N) (fill : P.SK)
    (g : Select.MapKey P N) (k : Nat) (A : Player P N M) (pad : Bits N) (lim : Game.QueryBound A (Q+1))
    (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K w) (d : Plain.Grid N Q H)
    (eq : ∀ i l, 0 < l.val → d i l = Select.raw g w i l) :
    Levels.tree R hh fill k pad (Wide.table w) (Select.book R.leaves w)
      (Levels.stage R hh fill w 0) A d =
      Levels.firstTree R hh g fill k (fun _ ↦ A) pad w := by
  have bound := Levels.queries R (Wide.table w) (Select.book R.leaves w) lim
  have many := open_range hh K e (Levels.adjust R w) k bound room
  have cover := (roots_positive many).script_roots (Public.covered_none _) 0 id
  have basis := Levels.tree_eq R hh fill k lim room valid e
  dsimp only at basis
  unfold Levels.firstTree Levels.tree
  dsimp only
  rw [← basis]
  refine cover.fill_eq fun p ok ↦ ?_
  rw [Plain.read,Plain.read]
  split
  · apply eq
    rw [FlexEnd.level_eq hh p ok.1.2.1]
    exact ok.2
  rfl

theorem grid_eq {P : Suite} {M Q H N : Nat} {K : Keys P} {w : Draw P M Q H}
    (R : Levels.Profile M Q) (hh : 0 < H) (e : P.SK ↪ Bits N) (fill : P.SK)
    (k : Nat) (A : Player P N M) (pad : Bits N) (lim : Game.QueryBound A (Q+1))
    (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K w) (d : Plain.Grid N Q H)
    (eq : ∀ i l, 0 < l.val → d i l = Select.raw (Select.plain e) w i l) :
    Levels.tree R hh fill k pad (Wide.table w) (Select.book R.leaves w)
      (Levels.stage R hh fill w 0) A d =
      Levels.firstTree R hh (Select.plain e) fill k (fun _ ↦ A) pad w :=
  mapped_grid_eq R hh e fill (Select.plain e) k A pad lim room valid d eq

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
