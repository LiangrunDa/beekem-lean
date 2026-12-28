module

public import Proofs.BeeKEM.PPT.Frontier.ClientSpace

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

section Prefix

variable {X R τ : Type} {V : Actor X R τ} {start reply : R → Word} {s : τ}

theorem enlarge {n' : Nat} (live : Limited V start reply n i s) (le : n ≤ n') :
    Limited V start reply n' i s := by
  induction live with
  | boot y h => exact .boot y (h.trans le)
  | after _ go y h ih => exact .after ih go y (h.trans le)

theorem finite_prefix (start reply : R → Word) (live : V.Reached i s) :
    ∃ n, Limited V start reply n i s := by
  induction live with
  | start y => exact ⟨_, .boot y le_rfl⟩
  | after _ go y ih =>
    obtain ⟨n,prev⟩ := ih
    exact ⟨max n (reply y).length, .after (enlarge prev (le_max_left _ _)) go y
      (le_max_right _ _)⟩

end Prefix

theorem Kept.inner {outer inner : Veil.Cache (User M) (P z)} (ok : Kept W z i n inner)
    (d : Nat) (req : Request (User M)) (y : Response (User M) (P z) (bits z))
    (hy : (responseCode S W z y).length ≤ n) :
    Kept W z (i+1) n (Veil.record inner req (Veil.answer (Veil.quiet _) d outer req y)) := by
  cases req with
  | compromise x => cases inner <;> exact ok.wait
  | _ => exact ok.record _ y hy

variable {τ : Type}

structure Traced (S : Setup P bits) (W : Wire P) (m q : Nat → Nat) (z k : Nat)
    (tape tags : Word) (room : Nat → Nat) (n : Nat)
    (C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ)
    (i : Nat) (s : Board (m z) (P z) (bits z) τ) : Prop where
  cfg : (header S m q z k).length ≤ room n
  outer : Kept W z i n s.2.1
  clean : Clean (q z) i s.2.2.1
  hello : (responseCode S W z s.2.2.2.1).length ≤ n
  inner : Kept W z i n s.2.2.2.2.1
  player : Limited C (entry (m := m) S W z tape tags) (responseCode S W z)
    (allowance room n) i s.2.2.2.2.2

variable {k : Nat} {a : Driver} {bound room : Nat → Nat} {B : Builder}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {tape tags : Word} {e : τ → Word} {s : Board (m z) (P z) (bits z) τ}

theorem Fit.traced (fit : Fit S m q B room)
    (live : Limited (adapt (S.fill z) (effective q z k) C)
      (windowInput k ∘ entry (m := m) S W z tape tags) (responseCode S W z) n i s)
    (le : i ≤ q z+1) : Traced S W m q z k tape tags room n C i s := by
  induction live with
  | boot y h =>
    rw [adapt_boot]
    have sub := (windowInput_length k (entry (m := m) S W z tape tags y)).trans h
    refine ⟨fit.header_le h, .empty, .start, ?_, .empty, .boot y
      (sub.trans (Nat.le_add_right _ _))⟩
    simp only [entry, Function.comp_apply, clientInput, TreeStack.size_pair] at sub
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans
      ((Nat.le_add_left _ _).trans sub))
  | @after i st r _ go y hy ih =>
    have lt : i < q z+1 := le
    have prev := ih lt.le
    obtain ⟨req,hreq⟩ := asked go
    rw [adapt_resume _ _ C st y req hreq]
    exact ⟨prev.cfg, prev.outer.record _ y hy, prev.clean.step lt req, prev.hello,
      prev.inner.inner st.1 req y hy, .after prev.player hreq _
        (fit.rebuild_le prev.cfg prev.hello prev.outer prev.inner lt.le st.1 req y hy)⟩

theorem Fit.reached (fit : Fit S m q B room)
    (live : (adapt (S.fill z) (effective q z k) C).Reached i s) (le : i ≤ q z+1) :
    ∃ n, Traced S W m q z k tape tags room n C i s := by
  obtain ⟨n,lim⟩ := finite_prefix (windowInput k ∘ entry (m := m) S W z tape tags)
    (responseCode S W z) live
  exact ⟨n,fit.traced lim le⟩

theorem Traced.size (seen : Traced S W m q z k tape tags room n C i s)
    (ok : Acts a C requestCode (entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound) (le : i ≤ q z+1) :
    (store S W m q z k e s).length ≤ reserve room bound n := by
  exact pack_le (seen.cfg.trans (by unfold spare; omega))
    (seen.hello.trans (by unfold spare; omega)) (seen.outer.spare_size seen.cfg le)
    (seen.inner.spare_size seen.cfg le) (seen.clean.spare_size seen.cfg le)
    (ok.size _ i _ seen.player le)

theorem Fit.acts (fit : Fit S m q B room) (k : Nat)
    (ok : Acts a C requestCode (entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound) :
    Acts (drive B S m q a) (adapt (S.fill z) (effective q z k) C) requestCode
      (windowInput k ∘ entry (m := m) S W z tape tags) (responseCode S W z)
      (store S W m q z k e) (q z+1) (reserve room bound) where
  boot := drive_boot B ok k
  move i s live le := by
    obtain ⟨_,tr⟩ := fit.reached (W := W) (tape := tape) (tags := tags) live le
    exact drive_move B ok s k tr.clean tr.player.reached le
  resume i s live lt _ go y := by
    obtain ⟨_,tr⟩ := fit.reached (W := W) (tape := tape) (tags := tags) live lt.le
    obtain ⟨req,hreq⟩ := asked go
    exact drive_resume B ok s k tr.clean (tr.outer.rank.trans_lt (Nat.succ_lt_succ lt))
      (tr.inner.rank.trans_lt (Nat.succ_lt_succ lt)) tr.player.reached lt req hreq y
  size _ _ _ live le := (fit.traced live le).size ok le

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView
