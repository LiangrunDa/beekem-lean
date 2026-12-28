module

public import Proofs.BeeKEM.PPT.Frontier.EndClientDrive

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.EndClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z k : Nat} {A : Type} {enc : A ↪ Word} {F : Code}

open ClientView
open Inspect (qTag qWho qSeen)
open TreeStack (size_pair size_unary)

variable {τ : Type}

structure Traced (S : Setup P bits) (W : Wire P) (m q : Nat → Nat) (z k : Nat)
    (tape tags : Word) (room : Nat → Nat) (n : Nat)
    (C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ)
    (i : Nat) (s : Observe.State (User (m z)) × τ) : Prop where
  cfg : (header S m q z k).length ≤ room n
  parameter : z ≤ n
  clean : Clean (q z) i s.1
  player : Limited C (entry (m := m) S W z tape tags) (responseCode S W z) n i s.2

variable {a : Driver} {bound room : Nat → Nat}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {tape tags : Word} {e : τ → Word} {s : Observe.State (User (m z)) × τ}
    {H : EndFilter.Test (User (m z))}

def store (m q : Nat → Nat) (z k : Nat) (e : τ → Word) (s : Observe.State (User (m z)) × τ) : Word :=
  ClientLast.pack (ClientLast.config (m z) (q z) (clipped q z k)) z (shadow (q z) s.1) (e s.2)

theorem next (H : EndFilter.Test (User (m z))) {req : Request (User (m z))}
    (go : (C.move s.2).value = .inr req) (y : Response (User (m z)) (P z) (bits z)) :
    ((EndFilter.machine H C).resume s y).value =
      ((Observe.step s.1 req).value,(C.resume s.2 y).value) := by
  simp only [EndFilter.machine, go]
  rfl

theorem traced (fit : Fit S m q treeBuilder room)
    (live : Limited (EndFilter.machine H C)
      (windowInput k ∘ entry (m := m) S W z tape tags) (responseCode S W z) n i s)
    (le : i ≤ q z+1) : Traced S W m q z k tape tags room n C i s := by
  induction live with
  | boot y h =>
    refine ⟨fit.header_le h, ?_, .start, .boot y ((windowInput_length k _).trans h)⟩
    simp only [Function.comp_apply, ClientView.entry, windowInput, clientInput, size_pair,
      size_unary] at h
    omega
  | @after i st req _ go y hy ih =>
    have lt : i < q z+1 := le
    have prev := ih lt.le
    have ask := EndFilter.sent go
    rw [next H ask]
    exact ⟨prev.cfg, prev.parameter, prev.clean.step lt req, .after prev.player ask y hy⟩

variable (ok : Acts a C requestCode (entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound)

include ok

theorem Traced.size (seen : Traced S W m q z k tape tags room n C i s) (le : i ≤ q z+1) :
    (store m q z k e s).length ≤ ClientLast.space room bound n := by
  have param := seen.parameter
  have cap := counts seen.cfg
  have hdr := Oracle.RandomBits.clipped_le q z k
  have log := seen.clean.spare_size seen.cfg le
  have mem := ok.size n i _ seen.player le
  have large : n + room n ≤ ClientView.spare room n := by unfold ClientView.spare; omega
  simp only [store, ClientLast.pack, ClientLast.config, size_pair, unaryWord_length,
    ClientLast.space, overhead]
  omega

theorem drive_boot (F : Code) (k : Nat) (y : Response (User (m z)) (P z) (bits z)) :
    (drive m q F a).boot (windowInput k (entry (m := m) S W z tape tags y)) =
      store m q z k e ((EndFilter.machine H C).boot y).value := by
  have init := ok.boot y
  simp only [ClientView.entry, Function.comp_apply] at init
  simp only [drive, ClientView.entry, Function.comp_apply, windowInput, clientInput, right_pair,
    ClientLast.setup, qTag, qWho, left_pair, size_unary]
  exact congrArg (ClientLast.pack (ClientLast.config (m z) (q z) (clipped q z k)) z (pair absent []))
    init

theorem drive_move (F : Code) (k : Nat) (reach : C.Reached i s.2) (le : i ≤ q z+1) :
    (drive m q F a).move (store m q z k e s) =
      command requestCode ((EndFilter.machine (test m q F z (clipped q z k)) C).move s).value := by
  simp only [drive, store, ClientLast.pack, ClientLast.config, qWho, qSeen, ctr, right_pair,
    left_pair, unaryWord_length, ok.move i _ reach le, EndFilter.machine]
  cases (C.move s.2).value with
  | inl b =>
    simp only [command, ite_true, report_value, EndFilter.output, test]
  | inr req => rfl

theorem drive_resume (F : Code) (k : Nat) (clean : Clean (q z) i s.1)
    (reach : C.Reached i s.2) (lt : i < q z+1) (req : Request (User (m z)))
    (go : (C.move s.2).value = .inr req) (y : Response (User (m z)) (P z) (bits z)) :
    (drive m q F a).resume (store m q z k e s, responseCode S W z y) =
      store m q z k e ((EndFilter.machine H C).resume s y).value := by
  have rank := clean.kept.rank.trans_lt (Nat.succ_lt_succ lt)
  simp only [drive, store, ClientLast.pack, ClientLast.config, qTag, qWho, qSeen, ctr,
    right_pair, left_pair, unaryWord_length, ok.move i _ reach lt.le, go, command,
    shadowStep_value treeBuilder _ _ rank, ok.resume i _ reach lt req go, next _ go]

omit ok in
theorem acts (fit : Fit S m q treeBuilder room) (F : Code) (k : Nat)
    (ok : Acts a C requestCode (entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound) :
    Acts (drive m q F a) (EndFilter.machine (test m q F z (clipped q z k)) C) requestCode
      (windowInput k ∘ entry (m := m) S W z tape tags) (responseCode S W z)
      (store m q z k e) (q z+1) (ClientLast.space room bound) where
  boot := drive_boot ok F k
  move i s live le := drive_move ok F k (EndFilter.reached live).1 le
  resume i s live lt req go y := by
    obtain ⟨n,lim⟩ := finite_prefix (windowInput k ∘ entry (m := m) S W z tape tags)
      (responseCode S W z) live
    have tr := traced fit lim lt.le
    exact drive_resume ok F k tr.clean tr.player.reached lt req (EndFilter.sent go) y
  size _ _ _ live le := (traced fit live le).size ok le

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.EndClient
