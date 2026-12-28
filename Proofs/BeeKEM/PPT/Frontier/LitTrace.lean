module

public import Proofs.BeeKEM.PPT.Frontier.LitModel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

namespace HistoryClient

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

open VisibleRoute.Prefix (index)
open TrimClient (memory info nextInfo space)

open TrimClient (Trace kept_inner rebuild_le)

variable {τ : Type}
variable {k : Nat} {a : Driver} {bound room : Nat → Nat}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {tape tags : Word} {e : τ → Word} {f : Code} {j : Nat}
    {s : Board (m z) (P z) (bits z) τ}

theorem trace (fit : Fit S m q treeBuilder room)
    (live : Limited (actor j (S.fill z) (effective q z k) C)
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
    let p := plan j st.1 st.2.1 (responseCode S W z y).length
    rw [resume_eq S W z j _ C st y req hreq, TrimClient.actor_resume p _ _ C st y req hreq]
    exact ⟨prev.cfg, prev.source, congrArg Nat.succ prev.count, prev.outer.record _ y hy,
      prev.clean.step lt req, prev.hello, kept_inner prev.inner p st.1 req y hy,
      .after prev.player hreq _ (rebuild_le fit prev.cfg prev.hello prev.outer prev.inner lt.le
        p st.1 req y hy)⟩

theorem reached (fit : Fit S m q treeBuilder room)
    (live : (actor j (S.fill z) (effective q z k) C).Reached i s) (le : i ≤ q z+1) :
    ∃ n, Trace S W m q z k tape tags room n C i s := by
  obtain ⟨n,lim⟩ := finite_prefix (windowInput k ∘ ClientView.entry (m := m) S W z tape tags)
    (responseCode S W z) live
  exact ⟨n,trace fit lim le⟩

theorem acts (fit : Fit S m q treeBuilder room) (matchesPlan : f ((z,k),tape) = j)
    (ok : Acts a C requestCode (windowInput k ∘ ClientView.entry (m := m) S W z tape tags)
      (responseCode S W z) e (q z+1) bound) :
    Acts (program S m q f a) (actor j (S.fill z) (effective q z k) C) requestCode
      (windowInput k ∘ ClientView.entry (m := m) S W z tape tags) (responseCode S W z)
      (memory S W m q z k tape e) (q z+1) (space room bound) where
  boot := program_boot ok f j
  move i s live le := by
    obtain ⟨_,tr⟩ := reached (W := W) (tape := tape) (tags := tags) fit live le
    exact program_move matchesPlan ok (tr.outer.rank.trans (Nat.succ_le_succ le)) tr.player.reached le
  resume i s live lt _ go y := by
    obtain ⟨_,tr⟩ := reached (W := W) (tape := tape) (tags := tags) fit live lt.le
    obtain ⟨req,hreq⟩ := requested go
    exact program_resume matchesPlan ok tr.clean (tr.outer.rank.trans_lt (Nat.succ_lt_succ lt))
      (tr.inner.rank.trans_lt (Nat.succ_lt_succ lt)) tr.player.reached lt req hreq y
  size _ _ _ live le := (trace fit live le).size ok le

end HistoryClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
