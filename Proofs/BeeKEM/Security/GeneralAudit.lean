module

public import Proofs.BeeKEM.Security.GeneralDisclosures

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P} {ops : Nat → Action U P}
  {all : View} {qs : List (Query U)} {c κ ctr : Nat} {a u : U} {τ : Tape P} {q : P.PK}
  {t l r : Tree U P} {v : Version P} {published : Finset P.PK}

theorem Knows.predecessor {vs : List (Version P)} {seed : P.PK → Prop}
    (h : Knows vs seed q) (out : ¬ seed q) :
    ∃ v ∈ vs, v.pk = q ∧ ∃ p ∈ v.recipients, Knows vs seed p := by
  cases h with
  | initial hs => exact (out hs).elim
  | step v hv hp prev => exact ⟨v, hv, rfl, _, hp, prev⟩

namespace PublicCheck

def layer (N : Network U P) (all : View) (published : Finset P.PK)
    (l r : Tree U P) : List (Version P) → Bool
  | [v] => decide (v.pk ∉ published) &&
      v.recipients.all (fun p ↦ decide (p ∈ l.resolve ++ r.resolve) || unused N all published p)
  | _ => true

def audit (N : Network U P) (all : View) (published : Finset P.PK) : Tree U P → Bool
  | .node l r w => audit N all published l && audit N all published r &&
      layer N all published l r w
  | _ => true

theorem layer_iff : layer N all published l r [v] = true ↔ v.pk ∉ published ∧
    ∀ p ∈ v.recipients, p ∈ l.resolve ++ r.resolve ∨ unused N all published p = true := by
  simp only [layer, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem audit_prune (N : Network U P) (all : View) (published : Finset P.PK) (t : Tree U P) :
    audit N all published (prune t) = audit N all published t := by
  induction t with
  | node a b w ia ib =>
    match w with
    | [] | [_] | _ :: _ :: _ => simp only [prune, audit, ia, ib, layer, resolve_prune]
  | _ => rfl

variable [DecidableEq U]

theorem audit_of_certified
    (cert : Certified (Registered N all) (broadcasts N all) t)
    (origin : ∀ p ∈ published, Registered N all p ∨ Internal (broadcasts N all) p)
    (secret : ∀ p, Stored p t → Internal (broadcasts N all) p → p ∉ published) :
    audit N all published t = true := by
  induction t with
  | node a b w ia ib =>
    rw [audit, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨ia cert.1 (fun p hs ↦ secret p (.inr (.inl hs))),
      ib cert.2.1 (fun p hs ↦ secret p (.inr (.inr hs)))⟩, ?_⟩
    match w with
    | [] | _ :: _ :: _ => rfl
    | [v] =>
      obtain ⟨hv, cover⟩ := cert.2.2 v rfl
      apply layer_iff.mpr
      refine ⟨secret _ (.inl ⟨v, List.mem_singleton_self _, rfl⟩) ⟨v, hv, rfl⟩, ?_⟩
      intro p hp
      by_cases inside : p ∈ a.resolve ++ b.resolve
      · exact .inl inside
      exact .inr (unused_iff.mpr ⟨fun visible ↦ inside (cover _ hp (origin _ visible)),
        .inl (fun internal ↦ inside (cover _ hp (.inr internal)))⟩)
  | _ => rfl

theorem audit_isolated (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (fresh : Fresh N ops all) (idx : Indexed N all t) (test : audit N all published t = true)
    (privateLeaf : ∀ x p, t.key x = some p → p ∉ published)
    (hq : q ∈ t.resolve) : ¬ Knows (broadcasts N all) (· ∈ published) q := by
  induction t generalizing q with
  | empty | tomb => contradiction
  | leaf x p =>
    obtain rfl := List.mem_singleton.mp hq
    have key : (Tree.leaf x q).key x = some q := by simp [Tree.key]
    intro known
    exact privateLeaf x q key (known.of_registered fresh ⟨x, idx.owner _ _ key⟩)
  | node a b w ia ib =>
    rw [audit, Bool.and_eq_true, Bool.and_eq_true] at test
    obtain ⟨⟨ta, tb⟩, top⟩ := test
    have below (p) (hp : p ∈ a.resolve ++ b.resolve) :
        ¬ Knows (broadcasts N all) (· ∈ published) p := by
      rcases List.mem_append.mp hp with ha | hb
      · exact ia idx.left ta (fun x y hx ↦ privateLeaf x y (by simp [Tree.key, hx])) ha
      · apply ib idx.right tb _ hb
        intro x y hx
        have absent := (idx.unique.2.2 x).resolve_right (by simp [hx])
        exact privateLeaf x y (by simp [Tree.key, absent, hx])
    match w with
    | [] | _ :: _ :: _ => exact below q hq
    | [v] =>
      obtain rfl := List.mem_singleton.mp hq
      obtain ⟨out, safe⟩ := layer_iff.mp top
      intro known
      obtain ⟨z, hz, eq, p, hp, pre⟩ := known.predecessor out
      obtain rfl := fresh.different.same z hz v (idx.covered.2.2 v rfl).1 eq
      rcases safe p hp with inside | clear
      · exact below _ inside pre
      · exact unused_isolated closed honest fresh clear pre

theorem audit_of_public (snap : Snapshots N qs all) (closed : N.dag.Closed all)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all) (hi : c ∈ all)
    (up : ops c = .update u τ)
    (test : check N all (prune (N.materialize (N.dag.atEvent c))) = true) :
    audit N all (disclosed N qs κ all c) (N.materialize (N.dag.atEvent c)) = true := by
  have idx := materialize_indexed honest (N.dag.event_subset closed hi)
  have chk := (check_iff (indexed_prune idx)).mp test
  obtain ⟨head, hr⟩ := head_layer hi honest up
  rw [← audit_prune]
  apply audit_of_certified chk.origins
  · intro p hp
    rcases mem_disclosed.mp hp with ex | other
    · exact .inl (ex.hasPersonal snap)
    · exact .inr (fresh.others hi head other).1
  · intro p hs inner hp
    rcases mem_disclosed.mp hp with ex | other
    · exact fresh.different.separate p (ex.hasPersonal snap) inner
    · obtain ⟨_, group, ne⟩ := fresh.others hi head other
      exact ne (chk.roots.root_only group hs (by simpa only [root_prune] using hr))

end PublicCheck

variable [DecidableEq U]

theorem BeePred.symbolic_audit (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (test : PublicCheck.audit N all (PublicCheck.disclosed N qs κ all c)
      (N.materialize (N.dag.atEvent c)) = true) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  have sub := N.dag.event_subset closed hi
  have idx := materialize_indexed honest sub
  obtain ⟨layer, root⟩ := head_layer hi honest up
  have eq : (fun p ↦ p ∈ PublicCheck.disclosed N qs κ all c) = Disclosed N qs κ all c :=
    funext fun _ ↦ propext PublicCheck.mem_disclosed
  rw [← eq]
  apply PublicCheck.audit_isolated closed honest fresh idx test _
    (by simp [Tree.resolve_of_root root])
  intro x p key hp
  rcases PublicCheck.mem_disclosed.mp hp with ex | other
  · exact safe.archive_separation snap fresh.personal hc sub
      (fun j hj ↦ honest j (sub hj)) ex x key
  · exact fresh.different.separate p ⟨x, idx.owner _ _ key⟩ (fresh.others hi layer other).1

end Proofs.BeeKEM.Security
