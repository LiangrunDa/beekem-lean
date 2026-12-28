module

public import Proofs.BeeKEM.PPT.Frontier.TrimClientMask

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

variable (S : Setup P bits) (W : Wire P) (z : Nat)

theorem retained_le (d : Nat) (held : Select.Book (P z)) :
    (bookCode S W z (held.take d)).length ≤ (bookCode S W z held).length :=
  length_encList_sublist encBits ((List.take_sublist d held).map (pairCode S W z))

theorem restore_le (fill : (P z).SK) (k : Nat) (ks : List (P z).PK)
    (d : Nat) (held : Select.Book (P z)) :
    (bookCode S W z (Redact.restore fill k ks (held.take d))).length ≤
      (bookCode S W z held).length + (bookCode S W z (Redact.restore fill k ks [])).length := by
  have front := (retained_le S W z k (held.take d)).trans (retained_le S W z d held)
  have tail := length_encList_sublist encBits
    (((List.drop_sublist ((held.take d).take k).length ks).map
      (fun x ↦ (x,fill))).map (pairCode S W z))
  simp only [Redact.restore, bookCode, List.take_nil, List.length_nil, List.drop_zero,
    List.nil_append, List.map_append, encList_append, List.length_append]
  exact Nat.add_le_add front tail

theorem snapshot_le (s t : Snapshot (User M) (P z)) (a b : Select.Book (P z))
    (len : (bookCode S W z a).length ≤ (bookCode S W z s.held).length +
      (bookCode S W z b).length) :
    (responseCode S W z (.inl (.snapshot {s with held := a}))).length ≤
      (responseCode S W z (.inl (.snapshot s))).length +
      (responseCode S W z (.inl (.snapshot {t with held := b}))).length := by
  unfold bookCode at len
  simp only [responseCode, replyCode, labelWord, snapshotCode, localWord, size_pair]
  omega

theorem trim_le (fill : (P z).SK) (k : Nat) (hello : Response (User M) (P z) (bits z))
    (outer inner : Veil.Cache (User M) (P z)) (p : Veil.Plan (User M)) (d : Nat)
    (req : Request (User M)) (y : Response (User M) (P z) (bits z)) :
    (responseCode S W z (Redact.rebuild fill k hello inner req (Veil.trim p d req y))).length ≤
      (responseCode S W z y).length + (responseCode S W z
        (Redact.rebuild fill k hello inner req (Veil.answer (Veil.quiet _) d outer req y))).length := by
  cases req with
  | compromise x =>
    rcases y with (_|_|_|_|_|⟨s⟩) | (_|_)
    all_goals try exact Nat.le_add_right _ _
    rcases hello with (⟨pki⟩|_|_|_|_|_) | (_|_)
    · exact snapshot_le S W z s (Veil.blank outer x) _ _
        (restore_le S W z fill k (Redact.publicKeys pki k inner x) (p d x).value s.held)
    all_goals
      exact snapshot_le S W z s (Veil.blank outer x) _ []
        ((retained_le S W z (p d x).value s.held).trans (Nat.le_add_right _ _))
  | _ => exact Nat.le_add_right _ _

variable {S W z}

theorem answer_cases {D : Suite} {N : Nat} (p : Veil.Plan (User M)) (d : Nat)
    (outer : Veil.Cache (User M) D) (req : Request (User M)) (y : Response (User M) D N) :
    Veil.answer p d outer req y = Veil.answer (Veil.quiet _) d outer req y ∨
      Veil.answer p d outer req y = Veil.trim p d req y := by
  cases req with
  | compromise x =>
    rw [Veil.answer]
    split
    · exact .inl rfl
    · exact .inr rfl
  | _ => exact .inl rfl

theorem kept_inner {outer inner : Veil.Cache (User M) (P z)} (ok : Kept W z i n inner)
    (p : Veil.Plan (User M)) (d : Nat) (req : Request (User M))
    (y : Response (User M) (P z) (bits z)) (hy : (responseCode S W z y).length ≤ n) :
    Kept W z (i+1) n (Veil.record inner req (Veil.answer p d outer req y)) := by
  rcases answer_cases p d outer req y with eq|eq
  · rw [eq]
    exact ok.inner d req y hy
  · rw [eq, Redact.record_trim]
    exact ok.record req y hy

theorem rebuild_le {k : Nat} {room : Nat → Nat}
    {hello : Response (User (m z)) (P z) (bits z)} {outer inner : Veil.Cache (User (m z)) (P z)}
    (fit : Fit S m q treeBuilder room) (cfg : (header S m q z k).length ≤ room n)
    (h : (responseCode S W z hello).length ≤ n)
    (o : Kept W z i n outer) (j : Kept W z i n inner) (le : i ≤ q z+1)
    (p : Veil.Plan (User (m z))) (d : Nat) (req : Request (User (m z)))
    (y : Response (User (m z)) (P z) (bits z)) (hy : (responseCode S W z y).length ≤ n) :
    (responseCode S W z (Redact.rebuild (S.fill z) (effective q z k) hello inner req
      (Veil.answer p d outer req y))).length ≤ 2 * allowance room n := by
  have blank := fit.rebuild_le cfg h o j le d req y hy
  rw [two_mul]
  rcases answer_cases p d outer req y with eq|eq
  · rw [eq]
    exact blank.trans (Nat.le_add_left _ _)
  · rw [eq]
    exact (trim_le S W z _ _ hello outer inner p d req y).trans
      (Nat.add_le_add (hy.trans (Nat.le_add_right _ _)) blank)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient
