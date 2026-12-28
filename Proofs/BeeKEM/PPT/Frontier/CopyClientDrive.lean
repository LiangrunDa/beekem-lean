module

public import Proofs.BeeKEM.PPT.Frontier.CopyClientReply

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies.Client

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Agreement
open Select.Meter (Actor)
open Inspect (qTag qWho qSeen qTag_time qWho_time qSeen_time)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {M Q z : Nat} {A : Type} {enc : A ↪ Word}

open TreeStack (size_pair size_unary)

abbrev Extract := Nat × Word → Word × Word

abbrev Fast (f : Extract) :=
  ComputableInPolyTime f (encProd encUnary encBits) (encProd encBits encBits)

def prepare (f : Extract) (x : Word) :=
  let data := f (qTag x, left (right x))
  let header := pair (left x) data.2
  let start := pair (left x) (pair data.1 (right (right x)))
  pair header start

def drive (m q : Nat → Nat) (f : Extract) (a : Driver) : Driver where
  boot x :=
    let input := prepare f x
    pair (left input) (a.boot (right input))
  move x := a.move (right x)
  resume x :=
    let header := left x.1
    let z := qTag header
    let st := right x.1
    let y := forward (m z) (q z) (right header) (a.move st).2.2 x.2
    pair header (a.resume (st,y))

variable {f : Extract} {a : Driver} {w tape table : Word}

theorem prepare_time (fast : Fast f) : ComputableInPolyTime (prepare f) encBits encBits := by
  have x := ComputableInPolyTime.id' (encIn := encBits)
  have z := left_time x
  have rest := right_time x
  have data := fast.comp ((qTag_time x).prod (left_time rest))
  exact pair_time (pair_time z data.snd') (pair_time z (pair_time data.fst' (right_time rest)))

theorem drive_time (sz : Sizes S m q r) (fast : Fast f) (time : a.Time) :
    (drive m q f a).Time := by
  have input := prepare_time fast
  refine ⟨pair_time (left_time input) (time.boot.comp (right_time input)),
    time.move.comp (right_time id'), ?_⟩
  have st := ComputableInPolyTime.fst encBits encBits
  have y := ComputableInPolyTime.snd encBits encBits
  have header := left_time st
  have z := qTag_time header
  have old := right_time st
  have req := (time.move.comp old).snd'.snd'
  have ans := forward_time (sz.members.comp z) (sz.queries.comp z) (right_time header) req y
  exact pair_time header (time.resume.comp (old.prod ans))

theorem prepare_value (eq : f (z,w) = (tape,table)) (y : Word) :
    prepare f (clientInput z w [] y) =
      pair (pair (encUnary z) table) (clientInput z tape [] y) := by
  simp only [prepare, clientInput, qTag, left_pair, right_pair, size_unary, eq]

structure Room (f : Extract) (room : Nat → Nat) : Prop where
  poly : PolynomiallyBounded room
  le : ∀ n, n ≤ room n
  start : ∀ n (x : Word), x.length ≤ n → (prepare f x).length ≤ room n

theorem room_exists (fast : Fast f) : ∃ room, Room f room := by
  obtain ⟨c,d,h⟩ := (prepare_time fast).polyBounded_length.exists_le
  refine ⟨fun n ↦ n + c*(n+1)^d, by fun_prop, fun _ ↦ Nat.le_add_right _ _, ?_⟩
  intro n x le
  have cap := h x
  simp only [encBits_apply] at cap
  exact cap.trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left
    (Nat.succ_le_succ le) d)).trans (Nat.le_add_left _ _))

def space (room bound : Nat → Nat) (n : Nat) := 2 * room n + 1 + bound (room n)

theorem space_poly {room bound : Nat → Nat} (pr : PolynomiallyBounded room)
    (pb : PolynomiallyBounded bound) : PolynomiallyBounded (space room bound) :=
  ((PolynomiallyBounded.const 2 |>.mul pr).add (.const 1)).add (pb.comp pr)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies.Client
