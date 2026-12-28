module

public import Proofs.BeeKEM.PPT.Frontier.CopyLaw
public import Proofs.BeeKEM.PPT.Frontier.CopyGuard
public import Proofs.BeeKEM.PPT.Frontier.CopyRender
public import Proofs.BeeKEM.PPT.Frontier.CopyWatch

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

variable {M Q H N : Nat} {P : Suite} {K : Keys P} {x y : Draw P M Q H}
    {hh : 0 < H} {c : Coord M Q}

open Cslib Turing.MultiTapeTM ComputableInPolyTime

def evaluate (k : Nat) (report : Word) : Bool :=
  Inspect.predicate (left report) (left (right report)) k && readBit (right (right report)) 0

theorem evaluate_time {A : Type} {enc : A ↪ Word} {k : A → Nat} {u : A → Word}
    (hk : ComputableInPolyTime k enc encUnary) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a ↦ evaluate (k a) (u a)) enc encBool := by
  have b := readBit_time.comp ((right_time (right_time hu)).prod (.const 0))
  have p := Inspect.predicate_time (left_time hu) (left_time (right_time hu)) hk
  exact bool_and' p b

theorem checked {t : Transcript (User M)} (k : Nat) (d : DagBound Q t.dag) :
    evaluate k (reportCode Q t) = true ↔ Game.Accept k true t := by
  simp only [evaluate,reportCode,left_pair,right_pair,Bool.and_eq_true,Inspect.predicate_iff d,
    Game.Accept]
  rfl

theorem tree_bound (c : Coord M Q) (hh : 0 < H) (e : P.SK ↪ Bits N) (fill : P.SK)
    (k : Nat) (A : Player P N M) (pad : Bits N) (lim : Game.QueryBound A (Q+1))
    (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K x) (p : ReadTree.Policy (Bits N)) :
    DagBound Q ((Levels.firstTree (pick c) hh (Select.plain e) fill k
      (fun _ ↦ A) pad x).eval p).dag :=
  mapped_bound (Select.plain_matches e) c hh fill k A pad lim room valid p

def test {τ : Type} (C : Actor (User M) (Response (User M) P N) τ)
    (hh : 0 < H) (c : Coord M Q) (e : P.SK ↪ Bits N) (fill : P.SK)
    (k : Nat) (pad : Bits N) (bit : Bool) (u : Bank P M Q) (s : Plain.Reserve P N M Q H) :=
  evaluate k (reportCode Q (view hh c e fill k pad (offset Q bit) bit (hidden u C fill k) s))

theorem test_iff {τ : Type} (C : Actor (User M) (Response (User M) P N) τ)
    (hh : 0 < H) (c : Coord M Q) (e : P.SK ↪ Bits N) (fill : P.SK)
    (k : Nat) (pad : Bits N) (bit : Bool) (u : Bank P M Q)
    (s t : Plain.Reserve P N M Q H)
    (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K s.1.1.1)
    (agree : Apart hh c s.1.1.1 t.1.1.1) (read : t.1.1.2 = s.1.1.2) :
    test C hh c e fill k pad bit u t = true ↔ Game.Accept k true
      (readout hh K e k (fun _ ↦ hidden u C fill k) pad bit (pick c) s) := by
  rw [test,recorded _ valid agree _ _ _ _ _ _ _ (bound u C fill k) room,read,
    checked k (tree_bound _ _ _ _ _ _ _ (bound u C fill k) room valid _)]
  exact watch c hh e fill k _ pad (bound u C fill k) (silent u C fill k) room valid _

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
