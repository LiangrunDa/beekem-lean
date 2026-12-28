module

public import Proofs.BeeKEM.Security.GeneralRecipients

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {s all : View} {i c κ ctr : Nat} {qs : List (Query U)}
  {seed : P.PK → Prop} {p q : P.PK} {a u : U} {τ : Tape P}

def SenderPositions (N : Network U P) (all s : View) : Prop :=
  ∀ i ∈ s, N.isUpdate i = true →
    NoRootBelow (IsGroup N all) (N.materialize (N.dag.atEvent i))

theorem RetainsNew.positions (h : RetainsNew N (N.dag.past c)) (hi : c ∈ all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all) :
    SenderPositions N all (N.dag.atEvent c) := by
  intro i mem _
  have past : N.dag.past i ⊆ N.dag.past c := by
    rcases Finset.mem_insert.mp mem with rfl | before
    · exact Finset.Subset.refl _
    · exact N.dag.trans before
  have his := N.dag.event_subset closed hi mem
  have prev := materialize_roots honest fresh (closed _ his)
    ((h.subset past).batches (N.dag.past_closed _))
  obtain ⟨_, send⟩ := honest _ his
  rw [Network.at_event, send, Action.apply_send]
  exact prev.next (materialize_space _ _) (by rw [← send]; exact fresh.subgroup his)

def PublicLeafAt (N : Network U P) (seed : P.PK → Prop) (s : View) : Prop :=
  ∃ i ∈ s, N.isUpdate i = true ∧ ∃ x p,
    (N.materialize (N.dag.atEvent i)).key x = some p ∧ seed p

omit [DecidableEq U] in
theorem Internal.mono (h : Internal (broadcasts N s) p) (sub : s ⊆ all) :
    Internal (broadcasts N all) p := by
  obtain ⟨v, hv, he⟩ := h
  obtain ⟨i, hi, hm⟩ := mem_broadcasts.mp hv
  exact ⟨v, mem_broadcasts.mpr ⟨i, sub hi, hm⟩, he⟩

namespace Knows

theorem source (h : Knows (broadcasts N all) seed q)
    (initial : ∀ p, seed p → Registered N all p ∨ Internal (broadcasts N all) p) :
    Registered N all q ∨ Internal (broadcasts N all) q := by
  cases h with
  | initial hs => exact initial _ hs
  | step v hv => exact .inr ⟨v, hv, rfl⟩

theorem of_registered (h : Knows (broadcasts N all) seed q) (fresh : Fresh N ops all)
    (hq : Registered N all q) : seed q := by
  cases h with
  | initial hs => exact hs
  | step v hv => exact (fresh.different.separate _ hq ⟨v, hv, rfl⟩).elim

theorem historical (h : Knows (broadcasts N all) seed q)
    (sub : s ⊆ all) (closed : N.dag.Closed s)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (pos : SenderPositions N all s)
    (initial : ∀ p, seed p → Registered N all p ∨
      (Internal (broadcasts N all) p ∧ IsGroup N all p))
    (target : Internal (broadcasts N s) q) : seed q ∨ PublicLeafAt N seed s := by
  induction h with
  | initial hs => exact .inl hs
  | @step p v hv hp prev ih =>
    obtain ⟨w, hw, he⟩ := target
    obtain ⟨i, hi, hm⟩ := mem_broadcasts.mp hw
    have same := fresh.different.same w (mem_broadcasts.mpr ⟨i, sub hi, hm⟩) v hv he
    subst w
    have past := closed i hi
    have src := prev.source (fun z hz ↦ (initial z hz).imp_right And.left)
    obtain ⟨update, leaf | below⟩ :=
      Recipient.broadcast honest fresh (sub hi) (past.trans sub) hm hp src
    · obtain ⟨x, hx⟩ := leaf
      have reg := (materialize_provenance (N := N)
        ((N.dag.event_subset closed hi).trans sub)).key hx
      exact .inr ⟨i, hi, update, x, p, hx, prev.of_registered fresh reg⟩
    · have inner := (materialize_provenance (N := N)
        (N.dag.event_subset closed hi)).stored below.stored
      rcases ih inner with hp | seen
      · rcases initial p hp with reg | ⟨_, group⟩
        · exact (fresh.different.separate p reg (inner.mono sub)).elim
        · exact (below.not_group (pos i hi update) group).elim
      · exact .inr seen

end Knows

theorem symbolic_private_history (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (fresh : Fresh N ops all) (hi : c ∈ all) (up : ops c = .update u τ)
    (positions : SenderPositions N all (N.dag.atEvent c))
    (reg : ∀ p, Exposed N qs κ p → Registered N all p)
    (privacy : ¬ PublicLeafAt N (Exposed N qs κ) (N.dag.atEvent c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  intro known
  have sub := N.dag.event_subset closed hi
  have layer := (head_layer hi honest up).1
  have target := layer.internal (show c ∈ N.dag.atEvent c from Finset.mem_insert_self ..)
  have seeds (z) (hz : Disclosed N qs κ all c z) :
      Registered N all z ∨ Internal (broadcasts N all) z ∧ IsGroup N all z := by
    rcases hz with ex | other
    · exact .inl (reg z ex)
    · obtain ⟨inner, group, _⟩ := fresh.others hi layer other
      exact .inr ⟨inner, group⟩
  rcases known.historical sub (N.dag.event_closed c) honest fresh positions seeds target with
    (ex | other) | ⟨i, mem, update, x, p, key, exposed⟩
  · exact fresh.different.separate _ (reg _ ex) (target.mono sub)
  · exact (fresh.others hi layer other).2.2 rfl
  · rcases exposed with ex | other
    · exact privacy ⟨i, mem, update, x, p, key, ex⟩
    · have visible := (materialize_provenance (N := N)
        ((N.dag.event_subset (N.dag.event_closed c) mem).trans sub)).key key
      exact fresh.different.separate _ visible (fresh.others hi layer other).1

theorem BeePred.symbolic_history (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (keep : RetainsNew N (N.dag.past c))
    (prior : ¬ PublicLeafAt N (Exposed N qs κ) (N.dag.past c)) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  apply symbolic_private_history closed honest fresh hi up (keep.positions hi closed honest fresh)
    (fun _ ex ↦ ex.hasPersonal snap)
  rintro ⟨i, mem, update, x, p, key, ex⟩
  rcases Finset.mem_insert.mp mem with rfl | hp
  · have sub := N.dag.event_subset closed hi
    exact safe.archive_separation snap fresh.personal hc sub (fun j hj ↦ honest j (sub hj)) ex x key
  · exact prior ⟨i, hp, update, x, p, key, ex⟩

theorem symbolic_no_compromise (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (fresh : Fresh N ops all) (hi : c ∈ all) (up : ops c = .update u τ)
    (keep : RetainsNew N (N.dag.past c))
    (none : ∀ x s, Query.compromise x s ∉ qs) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  have hidden (z) (ex : Exposed N qs κ z) : False := by
    obtain ⟨x, s, hx, _⟩ := ex
    exact none x s hx
  apply symbolic_private_history closed honest fresh hi up (keep.positions hi closed honest fresh)
    (fun z ex ↦ (hidden z ex).elim)
  rintro ⟨_, _, _, _, p, _, hp⟩
  exact hidden p hp

end Proofs.BeeKEM.Security
