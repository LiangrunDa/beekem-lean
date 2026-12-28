module

public import Proofs.BeeKEM.PPT.Frontier.ClientLastDrive

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientLast

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement ClientView
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Observe.Windows.Only (policy)
open TreeStack (size_pair size_unary)

variable {τ : Type}

structure Traced (S : Setup P bits) (W : Wire P) (m q : Nat → Nat) (z k : Nat)
    (tape tags : Word) (room : Nat → Nat) (n : Nat)
    (C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ)
    (i : Nat) (s : Board (m z) τ) : Prop where
  cfg : (header S m q z k).length ≤ room n
  left : s.1 + i = q z+1
  clean : Clean (q z) i s.2.1
  player : Limited C (entry (m := m) S W z tape tags) (responseCode S W z) n i s.2.2

variable {k : Nat} {a : Driver} {bound room : Nat → Nat} {B : Builder}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {tape tags : Word} {e : τ → Word} {s : Board (m z) τ}

def store (m q : Nat → Nat) (z k : Nat) (e : τ → Word) (s : Board (m z) τ) : Word :=
  pack (config (m z) (q z) (clipped q z k)) s.1 (shadow (q z) s.2.1) (e s.2.2)

theorem traced (fit : Fit S m q B room)
    (live : Limited (guard (q z) (clipped q z k) C)
      (windowInput k ∘ entry (m := m) S W z tape tags) (responseCode S W z) n i s)
    (le : i ≤ q z+1) : Traced S W m q z k tape tags room n C i s := by
  induction live with
  | boot y h =>
    exact ⟨fit.header_le h, rfl, .start, .boot y ((windowInput_length k _).trans h)⟩
  | @after i st r _ go y hy ih =>
    have lt : i < q z+1 := le
    have prev := ih lt.le
    have sum := prev.left
    have pos : 0 < st.1 := by omega
    have ask := sent pos go
    rw [next (q z) (clipped q z k) ask]
    exact ⟨prev.cfg, show st.1 - 1 + (i+1) = q z+1 by omega, prev.clean.step lt r,
      .after prev.player ask y hy⟩

theorem reached (fit : Fit S m q B room)
    (live : (guard (q z) (clipped q z k) C).Reached i s) (le : i ≤ q z+1) :
    ∃ n, Traced S W m q z k tape tags room n C i s := by
  obtain ⟨n,lim⟩ := finite_prefix (windowInput k ∘ entry (m := m) S W z tape tags)
    (responseCode S W z) live
  exact ⟨n,traced fit lim le⟩

def space (room bound : Nat → Nat) (n : Nat) := overhead room n + 5 + bound n

theorem space_poly (hp : PolynomiallyBounded room) (hb : PolynomiallyBounded bound) :
    PolynomiallyBounded (space room bound) := ((overhead_poly hp).add (.const 5)).add hb

variable (ok : Acts a C requestCode (entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound)

include ok

theorem Traced.size (seen : Traced S W m q z k tape tags room n C i s) (le : i ≤ q z+1) :
    (store m q z k e s).length ≤ space room bound n := by
  have rem := seen.left
  have cap := counts seen.cfg
  have hdr := Oracle.RandomBits.clipped_le q z k
  have log := seen.clean.spare_size seen.cfg le
  have mem := ok.size n i _ seen.player le
  have large : room n ≤ ClientView.spare room n := by unfold ClientView.spare; omega
  simp only [store, pack, config, size_pair, unaryWord_length, space, overhead]
  omega

variable (B : Builder)

theorem drive_boot (k : Nat) (y : Response (User (m z)) (P z) (bits z)) :
    (drive B m q a).boot (windowInput k (entry (m := m) S W z tape tags y)) =
      store m q z k e ((guard (q z) (clipped q z k) C).boot y).value := by
  have init := ok.boot y
  simp only [ClientView.entry, Function.comp_apply] at init
  simp only [drive, ClientView.entry, Function.comp_apply, windowInput, clientInput, right_pair,
    setup, config, qTag, qWho, left_pair, size_unary, unaryWord_length]
  exact congrArg (pack (config (m z) (q z) (clipped q z k)) (q z+1) (pair absent [])) init

theorem drive_move (k : Nat) (clean : Clean (q z) i s.2.1)
    (reach : C.Reached i s.2.2) (le : i ≤ q z+1) (sum : s.1 + i = q z+1) :
    (drive B m q a).move (store m q z k e s) =
      command requestCode ((guard (q z) (clipped q z k) C).move s).value := by
  simp only [drive, store, pack, qWho, qSeen, ctr, right_pair, left_pair, unaryWord_length,
    ok.move i _ reach le, guard, Monitor.Policy.code]
  cases rem : s.1 with
  | zero => rfl
  | succ d =>
    have lt : i < q z+1 := by omega
    cases (C.move s.2.2).value with
    | inl => rfl
    | inr req =>
      simp only [command, Nat.succ_ne_zero, Bool.false_eq_true, ite_false, Monitor.Policy.decideNext,
        test_value B (R := Response (User (m z)) (P z) (bits z)) _ _ req clean lt]
      split <;> rfl

theorem drive_resume (k : Nat) (clean : Clean (q z) i s.2.1)
    (reach : C.Reached i s.2.2) (lt : i < q z+1) (req : Request (User (m z)))
    (go : (C.move s.2.2).value = .inr req) (y : Response (User (m z)) (P z) (bits z)) :
    (drive B m q a).resume (store m q z k e s, responseCode S W z y) =
      store m q z k e ((guard (q z) (clipped q z k) C).resume s y).value := by
  have rank := clean.kept.rank.trans_lt (Nat.succ_lt_succ lt)
  simp only [drive, store, pack, config, qTag, qWho, qSeen, ctr, right_pair, left_pair,
    unaryWord_length, ok.move i _ reach lt.le, go, command, shadowStep_value B _ _ rank,
    ok.resume i _ reach lt req go, next _ _ go]

omit ok in
theorem acts (fit : Fit S m q B room) (k : Nat)
    (ok : Acts a C requestCode (entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound) :
    Acts (drive B m q a) (guard (q z) (clipped q z k) C) requestCode
      (windowInput k ∘ entry (m := m) S W z tape tags) (responseCode S W z)
      (store m q z k e) (q z+1) (space room bound) where
  boot := drive_boot ok B k
  move i s live le := by
    obtain ⟨_,tr⟩ := reached (W := W) (tape := tape) (tags := tags) fit live le
    exact drive_move ok B k tr.clean tr.player.reached le tr.left
  resume i s live lt req go y := by
    obtain ⟨_,tr⟩ := reached (W := W) (tape := tape) (tags := tags) fit live lt.le
    have rem := tr.left
    have pos : 0 < s.1 := by omega
    exact drive_resume ok B k tr.clean tr.player.reached lt req (sent pos go) y
  size _ _ _ live le := (traced fit live le).size ok le

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientLast
