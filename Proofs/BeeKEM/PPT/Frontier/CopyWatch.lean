module

public import Proofs.BeeKEM.PPT.Frontier.CopyProfile

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open IdealSecret SingleChallenge Batch.Path

open Neighborhood (Coord)

variable {M Q H N : Nat} {P : Suite} {K : Keys P} {x y : Draw P M Q H}

variable {g : Select.MapKey P N} {f : Transform (Draw P M Q H) N}

private theorem pick_valid (f : Transform (Draw P M Q H) N) (c : Neighborhood.Coord M Q) (hh : 0 < H) (e : P.SK ↪ Bits N)
    (k : Nat) (A : Player P N M) (lim : Game.QueryBound A (Q+1))
    (silent : Wide.NeverCompromise A) (room : Nat.clog 2 (Q+2) < H)
    (p : ReadTree.Policy (Bits N)) :
    (Evidence.observe k (Screen.view (generate M Q H hh K e) f k A x p)
      (HeaderLog.equalities (Wide.table x))).Valid (pick c) := by
  let D := generate M Q H hh K e
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) D f k A x p
  rw [eq]
  apply (Evidence.actual_valid (M := pick c) hh K e f k x y (fun _ ↦ false)
    A lim room (HeaderLog.equalities_faithful (Wide.table x))).mpr
  constructor
  · intro op _ _ _ _ _ l _ high
    simp only [pick] at high
    split at high <;> omega
  · intro a s leak
    exact (Common.no_snapshot (D.derived f).game silent k
      (fun _ ↦ false) (x,y) a s leak).elim

theorem mapped_watch {e : P.SK ↪ Bits N} (go : Select.Matches g e f) (c : Neighborhood.Coord M Q) (hh : 0 < H) (fill : P.SK)
    (k : Nat) (A : Player P N M) (pad : Bits N) (lim : Game.QueryBound A (Q+1))
    (silent : Wide.NeverCompromise A) (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K x)
    (p : ReadTree.Policy (Bits N)) :
    Game.Accept k true ((Levels.firstTree (pick c) hh g fill k
      (fun _ ↦ A) pad x).eval p) ↔
    Game.Accept k true (Screen.view (generate M Q H hh K e) f k A
      (Levels.adjust (pick c) x) p) := by
  let D := generate M Q H hh K e
  let y := Levels.adjust (pick c) x
  let B : Derived.Tagged P N M Q := fun _ ↦ A
  have basis : D.derivedView f (Levels.watched (pick c) B) k y =
      Levels.firstTree (pick c) hh g fill k B pad x :=
    Levels.firstTree_eq (pick c) hh g fill k B pad
      go (fun _ ↦ lim) room valid
  have eq : Screen.view D f k (Levels.watched (pick c) B y) y p =
      (Levels.firstTree (pick c) hh g fill k (fun _ ↦ A) pad x).eval p :=
    congrArg (ReadTree.eval p) basis
  rw [← eq]
  constructor
  · intro hit
    rw [Levels.watched_positive (pick c) hh K e f k B y p hit.2] at hit
    exact hit
  intro hit
  rw [Levels.watched_of_valid (M := pick c) (A := B) (x := y) (p := p)
    (hh := hh) (K := K) (e := e) (f := f) (k := k)
    (fun _ ↦ lim) room rfl hit.2 (pick_valid f c hh e k A lim silent room p)]
  exact hit

theorem mapped_bound {e : P.SK ↪ Bits N} (go : Select.Matches g e f) (c : Coord M Q) (hh : 0 < H) (fill : P.SK)
    (k : Nat) (A : Player P N M) (pad : Bits N) (lim : Game.QueryBound A (Q+1))
    (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K x) (p : ReadTree.Policy (Bits N)) :
    DagBound Q ((Levels.firstTree (pick c) hh g fill k
      (fun _ ↦ A) pad x).eval p).dag := by
  let D := generate M Q H hh K e
  let y := Levels.adjust (pick c) x
  let B : Derived.Tagged P N M Q := fun _ ↦ A
  let C := Levels.watched (pick c) B y
  have eq : D.derivedView f (Levels.watched (pick c) B) k y =
      Levels.firstTree (pick c) hh g fill k B pad x :=
    Levels.firstTree_eq (pick c) hh g fill k B pad
      go (fun _ ↦ lim) room valid
  obtain ⟨u,act,_⟩ := Screen.simulate (fun _ ↦ true) D f k C y p
  rw [← eq]
  change DagBound Q (Screen.view D f k C y p).dag
  rw [act]
  exact Ranking.dag_bound (Replay.Script.derived hh room D f k (y,u)
    (fun _ ↦ false) C (Levels.queries _ _ _ lim))

variable {P : Suite} {M Q H N : Nat} {K : Keys P} {w : Draw P M Q H}

theorem watch (c : Neighborhood.Coord M Q) (hh : 0 < H) (e : P.SK ↪ Bits N) (fill : P.SK)
    (k : Nat) (A : Player P N M) (pad : Bits N) (lim : Game.QueryBound A (Q+1))
    (silent : Wide.NeverCompromise A) (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K w)
    (p : ReadTree.Policy (Bits N)) :
    Game.Accept k true ((Levels.firstTree (pick c) hh (Select.plain e) fill k
      (fun _ ↦ A) pad w).eval p) ↔
    Game.Accept k true (Screen.view (generate M Q H hh K e) Data.unchanged k A
      (Levels.adjust (pick c) w) p) :=
  mapped_watch (Select.plain_matches e) c hh fill k A pad lim silent room valid p

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
