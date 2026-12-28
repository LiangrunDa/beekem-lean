module

public import Proofs.BeeKEM.PPT.Frontier.TrimClientModel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement Levels.Family ClientView
open Inspect (qTag qWho qTarget qSeen)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z : Nat} {A : Type} {enc : A ↪ Word}

def space (room bound : Nat → Nat) (n : Nat) :=
  overhead room n + 1 + reserve room (fun h ↦ bound (2*h)) n

theorem space_poly {room bound : Nat → Nat} (hr : PolynomiallyBounded room)
    (hb : PolynomiallyBounded bound) : PolynomiallyBounded (space room bound) :=
  ((overhead_poly hr).add (.const 1)).add
    (reserve_poly hr (hb.comp ((PolynomiallyBounded.const 2).mul .id)))

variable {τ : Type}

structure Trace (S : Setup P bits) (W : Wire P) (m q : Nat → Nat) (z k : Nat)
    (tape tags : Word) (room : Nat → Nat) (n : Nat)
    (C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ)
    (i : Nat) (s : Board (m z) (P z) (bits z) τ) : Prop where
  cfg : (ClientView.header S m q z k).length ≤ room n
  source : z ≤ n ∧ k ≤ n ∧ tape.length ≤ n
  count : s.1 = i
  outer : Kept W z i n s.2.1
  clean : Clean (q z) i s.2.2.1
  hello : (responseCode S W z s.2.2.2.1).length ≤ n
  inner : Kept W z i n s.2.2.2.2.1
  player : Limited C (windowInput k ∘ ClientView.entry (m := m) S W z tape tags)
    (responseCode S W z) (2 * allowance room n) i s.2.2.2.2.2

variable {k : Nat} {a : Driver} {bound room : Nat → Nat}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {tape tags : Word} {e : τ → Word} {f : Code} {p : Veil.Plan (User (m z))}
    {s : Board (m z) (P z) (bits z) τ}

theorem trace (fit : Fit S m q treeBuilder room)
    (live : Limited (actor p (S.fill z) (effective q z k) C)
      (windowInput k ∘ ClientView.entry (m := m) S W z tape tags) (responseCode S W z) n i s)
    (le : i ≤ q z+1) : Trace S W m q z k tape tags room n C i s := by
  induction live with
  | boot y h =>
    rw [actor_boot]
    have large : n ≤ 2 * allowance room n := by unfold allowance; omega
    refine ⟨fit.header_le h, ?_, rfl, .empty, .start,
      show (responseCode S W z y).length ≤ n from ?_, .empty, .boot y (h.trans large)⟩
    all_goals
      simp only [Function.comp_apply, ClientView.entry, windowInput, clientInput, size_pair,
        size_unary] at h
      omega
  | @after i st r _ go y hy ih =>
    have lt : i < q z+1 := le
    have prev := ih lt.le
    obtain ⟨req,hreq⟩ := requested go
    rw [actor_resume p _ _ C st y req hreq]
    exact ⟨prev.cfg, prev.source, congrArg Nat.succ prev.count, prev.outer.record _ y hy,
      prev.clean.step lt req, prev.hello, kept_inner prev.inner p st.1 req y hy,
      .after prev.player hreq _ (rebuild_le fit prev.cfg prev.hello prev.outer prev.inner lt.le
        p st.1 req y hy)⟩

theorem reached (fit : Fit S m q treeBuilder room)
    (live : (actor p (S.fill z) (effective q z k) C).Reached i s) (le : i ≤ q z+1) :
    ∃ n, Trace S W m q z k tape tags room n C i s := by
  obtain ⟨n,lim⟩ := finite_prefix (windowInput k ∘ ClientView.entry (m := m) S W z tape tags)
    (responseCode S W z) live
  exact ⟨n,trace fit lim le⟩

theorem Trace.size (seen : Trace S W m q z k tape tags room n C i s)
    (ok : Acts a C requestCode (windowInput k ∘ ClientView.entry (m := m) S W z tape tags)
      (responseCode S W z) e (q z+1) bound) (le : i ≤ q z+1) :
    (memory S W m q z k tape e s).length ≤ space room bound n := by
  have msg : (ClientView.store S W m q z k e s).length ≤
      reserve room (fun h ↦ bound (2*h)) n :=
    pack_le (seen.cfg.trans (by unfold ClientView.spare; omega))
      (seen.hello.trans (by unfold ClientView.spare; omega)) (seen.outer.spare_size seen.cfg le)
      (seen.inner.spare_size seen.cfg le) (seen.clean.spare_size seen.cfg le)
      (ok.size _ i _ seen.player le)
  have cap := (counts seen.cfg).2
  have src := seen.source
  have cnt := seen.count
  have large : n + room n ≤ ClientView.spare room n := by unfold ClientView.spare; omega
  rw [memory, size_pair, space]
  refine Nat.add_le_add ?_ msg
  simp only [info, size_pair, unaryWord_length, overhead]
  omega

theorem acts (fit : Fit S m q treeBuilder room) (matchesPlan : Matches f z k tape p)
    (ok : Acts a C requestCode (windowInput k ∘ ClientView.entry (m := m) S W z tape tags)
      (responseCode S W z) e (q z+1) bound) :
    Acts (program S m q f a) (actor p (S.fill z) (effective q z k) C) requestCode
      (windowInput k ∘ ClientView.entry (m := m) S W z tape tags) (responseCode S W z)
      (memory S W m q z k tape e) (q z+1) (space room bound) where
  boot := program_boot ok f p
  move i s live le := by
    obtain ⟨_,tr⟩ := reached (W := W) (tape := tape) (tags := tags) fit live le
    exact program_move matchesPlan ok tr.clean tr.player.reached le
  resume i s live lt _ go y := by
    obtain ⟨_,tr⟩ := reached (W := W) (tape := tape) (tags := tags) fit live lt.le
    obtain ⟨req,hreq⟩ := requested go
    exact program_resume matchesPlan ok tr.clean (tr.outer.rank.trans_lt (Nat.succ_lt_succ lt))
      (tr.inner.rank.trans_lt (Nat.succ_lt_succ lt)) tr.player.reached lt req hreq y
  size _ _ _ live le := (trace fit live le).size ok le

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient
