module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartRepeat

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable {j a c e f k : Nat} {M : Finset U} {keep : Nat → Bool} {S : Finset U}

theorem no_later_added
    (fixed : ∀ j ∈ xs, Fixed u (N.msg j))
    (skip : ∀ j ∈ xs, keep j = false → MaySkip N M x keep xs j ∨ Duplicate N t xs j)
    (last : ∀ a ∈ xs, keep a = true → ¬ (N.msg a).Adds x)
    (near : Together u x d (Batch.pass t ((xs.filter keep).map N.msg))) :
    Together u x d (Batch.pass t (xs.map N.msg)) := by
  refine no_later_join (M := M) fixed ?_ last near
  intro j hj no
  rcases skip j hj no with good|dup
  · exact good
  exact ⟨dup.stays x,fun a ha _ yes add ↦ (last _ ha yes add).elim⟩

theorem filtered_duplicates (ready : Ready u t) (sorted : xs.SortedLT)
    (fixed : ∀ j ∈ xs, Fixed u (N.msg j))
    (skip : ∀ j ∈ xs, keep j = false → MaySkip N M x keep xs j ∨ Duplicate N t xs j)
    (near : Together u x d (Batch.pass t ((xs.filter keep).map N.msg))) :
    Shared M u x d (Batch.pass t (xs.map N.msg)) := by
  induction xs generalizing t with
  | nil => exact near.shared
  | cons j xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp sorted.pairwise
    have first := fixed j List.mem_cons_self
    have rest (a) (ha : a ∈ xs) := fixed a (List.mem_cons_of_mem _ ha)
    have next := ready.one first
    have step := ih next (List.sortedLT_iff_pairwise.mpr tail) rest
      (fun a ha no ↦ (skip a (List.mem_cons_of_mem _ ha) no).imp
        MaySkip.tail (fun dup ↦ dup.tail (lt a ha) lt))
    rw [List.filter_cons] at near
    split at near
    · exact step near
    rename_i no
    rcases (skip j List.mem_cons_self (Bool.eq_false_iff.mpr no)).symm with dup|miss
    · exact step (by rw [dup.no_effect lt]; exact near)
    by_cases later : ∃ a ∈ xs, keep a = true ∧ (N.msg a).Adds x
    · obtain ⟨a,ha,yes,add⟩ := later
      have sk := miss.before a (List.mem_cons_of_mem _ ha) (lt _ ha) yes add
      rcases sk.effect ready first lt d with
        le|⟨y,tag,here,last⟩
      · apply step
        refine transfer ready next ?_ le near
        intro z hz
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
        exact rest _ (List.mem_filter.mp ha).1
      · refine ⟨y,.inr tag,stay_near (t := Batch.applyOne t (N.msg j)) (ms := xs.map N.msg) here ?_ last⟩
        intro z hz
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
        exact rest _ ha
    · refine (no_later_added (xs := j :: xs) (keep := keep) fixed skip ?_ ?_).shared
      · intro a ha yes add
        rcases List.mem_cons.mp ha with rfl|ha
        · exact no yes
        exact later ⟨a,ha,yes,add⟩
      rw [List.filter_cons,ite_eq_right no]
      exact near

end Proofs.BeeKEM.Security.Proximity
