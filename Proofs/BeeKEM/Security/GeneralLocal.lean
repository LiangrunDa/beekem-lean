module

public import Proofs.BeeKEM.Security.GeneralResolution

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {s all : View} {t l r : Tree U P}
  {w : List (Version P)} {p : P.PK} {keys : Finset P.PK}

namespace PublicCheck

def issued (N : Network U P) (all : View) : Finset P.PK :=
  insert N.initial ((all.sort.filterMap fun i ↦ (N.msg i).fresh.map Prod.snd).toFinset ∪
    ((broadcasts N all).map Version.pk).toFinset)

def groups (N : Network U P) (all : View) : Finset P.PK :=
  (all.sort.filterMap fun i ↦ (N.msg i).versions[0]?.map Version.pk).toFinset

theorem mem_groups : p ∈ groups N all ↔ IsGroup N all p := by
  simp [groups, IsGroup, Layer, Option.map_eq_some_iff]

def count (keys : Finset P.PK) (l r : Tree U P) : List (Version P) → Bool
  | [v] => decide ((v.recipients.toFinset ∩ keys).card ≤ (l.resolve ++ r.resolve).toFinset.card)
  | _ => true

def counts (keys : Finset P.PK) : Tree U P → Bool
  | .node l r w => counts keys l && counts keys r && count keys l r w
  | _ => true

def avoids (keys : Finset P.PK) : Tree U P → Bool
  | .node l r w => w.all (fun v ↦ v.pk ∉ keys) && avoids keys l && avoids keys r
  | _ => true

def positions (keys : Finset P.PK) : Tree U P → Bool
  | .node l r _ => avoids keys l && avoids keys r
  | _ => true

def check (N : Network U P) (all : View) (t : Tree U P) : Bool :=
  counts (issued N all) t && positions (groups N all) t

theorem avoids_iff : avoids keys t = true ↔ ∀ p ∈ keys, ¬ Stored p t := by
  induction t with
  | node a b w ia ib =>
    simp only [avoids, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ia, ib, Stored]
    constructor
    · rintro ⟨⟨hw, ha⟩, hb⟩ p hp (⟨v, hv, rfl⟩ | h | h)
      · exact hw v hv hp
      · exact ha p hp h
      · exact hb p hp h
    · intro h
      exact ⟨⟨fun v hv hp ↦ h _ hp (.inl ⟨v, hv, rfl⟩),
        fun p hp ha ↦ h _ hp (.inr (.inl ha))⟩, fun p hp hb ↦ h _ hp (.inr (.inr hb))⟩
  | _ => simp [avoids, Stored]

theorem positions_iff :
    positions (groups N all) t = true ↔ NoRootBelow (IsGroup N all) t := by
  cases t with
  | node =>
    simp only [positions, Bool.and_eq_true, avoids_iff, mem_groups, NoRootBelow]
    exact ⟨fun ⟨ha, hb⟩ p hp ↦ ⟨ha p hp, hb p hp⟩,
      fun h ↦ ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩⟩
  | _ => simp [positions, NoRootBelow]

def prune : Tree U P → Tree U P
  | .node a b w => .node (prune a) (prune b) (match w with | [v] => [v] | _ => [])
  | t => t

@[simp] theorem root_prune (t : Tree U P) : (prune t).root = t.root := by
  cases t with
  | node a b w => match w with | [] | [_] | _ :: _ :: _ => rfl
  | _ => rfl

@[simp] theorem resolve_prune (t : Tree U P) : (prune t).resolve = t.resolve := by
  induction t with
  | node a b w ia ib =>
    match w with
    | [_] => rfl
    | [] | _ :: _ :: _ => exact congrArg₂ List.append ia ib
  | _ => rfl

theorem covered_prune {vs : List (Version P)} (h : Covered vs t) : Covered vs (prune t) := by
  induction t with
  | node a b w ia ib =>
    match w with
    | [_] =>
      refine ⟨ia h.1, ib h.2.1, fun v hv ↦ ?_⟩
      simpa only [resolve_prune] using h.2.2 v hv
    | [] | _ :: _ :: _ => exact Covered.blank (ia h.1) (ib h.2.1)
  | _ => exact h

variable [DecidableEq U]

theorem mem_issued : p ∈ issued N all ↔ Registered N all p ∨ Internal (broadcasts N all) p := by
  simp only [issued, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_filterMap,
    List.mem_map, Finset.mem_sort, Option.map_eq_some_iff]
  constructor
  · rintro (rfl | ⟨i, hi, ⟨x, q⟩, he, rfl⟩ | h)
    · exact .inl (registered_creator _ _)
    · exact .inl (registered_fresh hi he)
    · exact .inr h
  · rintro (⟨x, n, hn, he⟩ | h)
    · rcases Finset.mem_insert.mp (Finset.mem_filter.mp hn).1 with rfl | hm
      · simp [Network.personal] at he
        exact .inl he.2.symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        cases hf : (N.msg i).fresh with
        | none => simp [Network.personal, hf] at he
        | some pair =>
          simp [Network.personal, hf] at he
          exact .inr (.inl ⟨i, hi, pair, hf, he.2⟩)
    · exact .inr (.inr h)

@[simp] theorem key_prune (t : Tree U P) (x : U) : (prune t).key x = t.key x := by
  induction t with
  | node a b w ia ib => simp only [prune, Tree.key, ia, ib]
  | _ => rfl

theorem unique_prune (h : t.Unique) : (prune t).Unique := by
  induction t with
  | node a b w ia ib =>
    exact ⟨ia h.1, ib h.2.1, by simpa only [Tree.Apart, key_prune] using h.2.2⟩
  | _ => exact h

theorem indexed_prune (h : Indexed N all t) : Indexed N all (prune t) :=
  ⟨unique_prune h.unique, by simpa only [key_prune] using h.owner, covered_prune h.covered⟩

theorem count_iff (h : Indexed N all (.node l r w)) :
    count (issued N all) l r w = true ↔
      ∀ v, w = [v] → v ∈ broadcasts N all ∧
        ∀ p ∈ v.recipients, Registered N all p ∨ Internal (broadcasts N all) p →
          p ∈ l.resolve ++ r.resolve := by
  match w with
  | [] | _ :: _ :: _ => simp [count]
  | [v] =>
    obtain ⟨hv, _, fwd⟩ := h.covered.2.2 v rfl
    have sub : (l.resolve ++ r.resolve).toFinset ⊆ v.recipients.toFinset ∩ issued N all := by
      intro p hp
      have hm := List.mem_toFinset.mp hp
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (fwd p hm),
        mem_issued.mpr (h.blank.source hm)⟩
    rw [count, decide_eq_true_eq]
    constructor
    · intro le a ha
      cases ha
      refine ⟨hv, fun p hp hi ↦ List.mem_toFinset.mp ?_⟩
      rw [Finset.eq_of_subset_of_card_le sub le]
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hp, mem_issued.mpr hi⟩
    · intro rev
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hm, hi⟩ := Finset.mem_inter.mp hp
      exact List.mem_toFinset.mpr ((rev v rfl).2 p (List.mem_toFinset.mp hm) (mem_issued.mp hi))

theorem counts_iff (h : Indexed N all t) :
    counts (issued N all) t = true ↔ Certified (Registered N all) (broadcasts N all) t := by
  induction t with
  | leaf x p =>
    exact iff_of_true rfl ⟨x, h.owner x p (by simp [Tree.key])⟩
  | node a b w ia ib =>
    rw [counts, Bool.and_eq_true, Bool.and_eq_true, ia h.left, ib h.right, count_iff h]
    exact and_assoc
  | _ => simp [counts, Certified]

theorem check_iff (h : Indexed N all t) : check N all t = true ↔ Checked N all t := by
  rw [check, Bool.and_eq_true, counts_iff h, positions_iff]
  exact ⟨fun ⟨cert, pos⟩ ↦ ⟨h.unique, cert, pos⟩, fun a ↦ ⟨a.origins, a.roots⟩⟩

end PublicCheck

variable [DecidableEq U] {K : Keys P} {ops : Nat → Action U P}
  {c κ ctr : Nat} {qs : List (Query U)} {a u : U} {τ : Tape P}

theorem checked_iff_public (honest : N.Honest K ops all) (sub : s ⊆ all) :
    Checked N all (N.materialize s) ↔ PublicCheck.check N all (N.materialize s) = true :=
  (PublicCheck.check_iff (materialize_indexed honest sub)).symm

theorem BeePred.symbolic_public (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hc : Query.challenge a ctr c ∈ qs) (hi : c ∈ all) (up : ops c = .update u τ)
    (test : PublicCheck.check N all (PublicCheck.prune (N.materialize (N.dag.atEvent c))) = true) :
    ¬ Knows (broadcasts N all) (Disclosed N qs κ all c)
      (τ.key (N.materialize (N.dag.past c)).depth) := by
  obtain ⟨layer, hr⟩ := head_layer hi honest up
  have sub := N.dag.event_subset closed hi
  have h := (PublicCheck.check_iff
    (PublicCheck.indexed_prune (materialize_indexed honest sub))).mp test
  exact h.origins.blocks (leaked := Exposed N qs κ) (revealed := OtherGroup N all c)
    fresh.different h.unique (by simpa only [PublicCheck.root_prune] using hr) h.roots
    (fun _ he ↦ ⟨he.hasPersonal snap, by
      simpa only [PublicCheck.key_prune] using safe.archive_separation snap fresh.personal hc sub
        (fun j hj ↦ honest j (sub hj)) he⟩)
    (fun _ he ↦ fresh.others hi layer he)

end Proofs.BeeKEM.Security
