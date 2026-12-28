module

public import Proofs.BeeKEM.Security.GeneralBranches

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P} {ops : Nat → Action U P}
  {s all : View} {qs : List (Query U)} {c κ : Nat} {p q : P.PK}
  {seed : P.PK → Prop} {published : Finset P.PK}

theorem Knows.internal_of_not_seed {vs : List (Version P)} (h : Knows vs seed p)
    (out : ¬ seed p) : Internal vs p := by
  cases h with
  | initial hs => exact (out hs).elim
  | step v hv => exact ⟨v, hv, rfl⟩

variable [DecidableEq U]

theorem Knows.read_in_view (h : Knows (broadcasts N all) seed q)
    (sub : s ⊆ all) (closed : N.dag.Closed s)
    (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (target : Internal (broadcasts N s) q) (out : ¬ seed q) :
    ∃ v ∈ broadcasts N s, ∃ p ∈ v.recipients, seed p := by
  induction h with
  | initial hs => exact (out hs).elim
  | @step p v hv hp prev ih =>
    obtain ⟨w, hw, he⟩ := target
    obtain ⟨i, hi, hm⟩ := mem_broadcasts.mp hw
    have same := fresh.different.same w (mem_broadcasts.mpr ⟨i, sub hi, hm⟩) v hv he
    subst w
    by_cases seedp : seed p
    · exact ⟨v, hw, p, hp, seedp⟩
    have inner := prev.internal_of_not_seed seedp
    obtain ⟨_, leaf | below⟩ :=
      Recipient.broadcast honest fresh (sub hi) ((closed _ hi).trans sub) hm hp (.inr inner)
    · obtain ⟨x, hx⟩ := leaf
      have reg := (materialize_provenance (N := N)
        ((N.dag.event_subset closed hi).trans sub)).key hx
      exact (fresh.different.separate _ reg inner).elim
    · exact ih ((materialize_provenance (N := N)
        (N.dag.event_subset closed hi)).stored below.stored) seedp

namespace PublicCheck

def compromised (N : Network U P) (κ : Nat) : Query U → List P.PK
  | .compromise x seen => N.archive seen x (.last κ)
  | _ => []

def disclosed (N : Network U P) (qs : List (Query U)) (κ : Nat) (all : View) (c : Nat) :
    Finset P.PK :=
  (qs.flatMap (compromised N κ)).toFinset ∪ groups N (all.erase c)

theorem mem_disclosed :
    p ∈ disclosed N qs κ all c ↔ Disclosed N qs κ all c p := by
  rw [disclosed, Finset.mem_union, List.mem_toFinset, List.mem_flatMap, mem_groups]
  apply or_congr
  · constructor
    · rintro ⟨q, hq, mem⟩
      cases q with
      | compromise x seen => exact ⟨x, seen, hq, mem⟩
      | _ => contradiction
    · rintro ⟨x, seen, hx, he⟩
      exact ⟨.compromise x seen, hx, he⟩
  · constructor
    · rintro ⟨i, hi, layer⟩
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
      exact ⟨i, mem, ne, layer⟩
    · rintro ⟨i, hi, ne, layer⟩
      exact ⟨i, Finset.mem_erase.mpr ⟨ne, hi⟩, layer⟩

def unused (N : Network U P) (all : View) (published : Finset P.PK) (p : P.PK) : Bool :=
  decide (p ∉ published) &&
    (decide (p ∉ (broadcasts N all).map Version.pk) ||
      all.sort.any fun i ↦ decide (p ∈ (N.msg i).versions.map Version.pk) &&
        (broadcasts N (N.dag.atEvent i)).all fun v ↦ v.recipients.all fun z ↦ z ∉ published)

omit [DecidableEq U] in
theorem unused_iff :
    unused N all published p = true ↔ p ∉ published ∧
      (¬ Internal (broadcasts N all) p ∨
        ∃ i ∈ all, Internal (N.msg i).versions p ∧
          ∀ v ∈ broadcasts N (N.dag.atEvent i), ∀ q ∈ v.recipients, q ∉ published) := by
  simp only [unused, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
    Finset.mem_sort, List.all_eq_true, Internal, List.mem_map]

theorem unused_isolated (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (fresh : Fresh N ops all) (test : unused N all published p = true) :
    ¬ Knows (broadcasts N all) (· ∈ published) p := by
  intro known
  obtain ⟨out, hidden | ⟨i, hi, ⟨v, hv, eq⟩, clear⟩⟩ := unused_iff.mp test
  · exact hidden (known.internal_of_not_seed out)
  · have inner : Internal (broadcasts N (N.dag.atEvent i)) p :=
      ⟨v, mem_broadcasts.mpr ⟨i, Finset.mem_insert_self .., hv⟩, eq⟩
    obtain ⟨a, ha, q, hq, hp⟩ := known.read_in_view (N.dag.event_subset closed hi)
      (N.dag.event_closed _) honest fresh inner out
    exact clear _ ha _ hq hp

end PublicCheck
end Proofs.BeeKEM.Security
