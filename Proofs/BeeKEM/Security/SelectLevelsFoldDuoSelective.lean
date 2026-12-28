module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoFilter

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {M : Finset U} {i j : Nat} {xs : List Nat} {keep : Nat → Bool}

structure MaySkip (N : Network U P) (M : Finset U) (x : U)
    (keep : Nat → Bool) (xs : List Nat) (j : Nat) : Prop where
  stays : ¬ (N.msg j).Removes x
  before : ∀ a ∈ xs, j < a → keep a = true → (N.msg a).Adds x → Skippable N M xs j

omit [DecidableEq U] in
theorem MaySkip.tail (h : MaySkip N M x keep (i :: xs) j) :
    MaySkip N M x keep xs j :=
  ⟨h.stays,fun a ha lt h₁ h₂ ↦ (h.before a (List.mem_cons_of_mem _ ha) lt h₁ h₂).tail⟩

theorem no_later_join
    (fixed : ∀ j ∈ xs, Fixed u (N.msg j))
    (skip : ∀ j ∈ xs, keep j = false → MaySkip N M x keep xs j)
    (last : ∀ a ∈ xs, keep a = true → ¬ (N.msg a).Adds x)
    (near : Together u x d (Batch.pass t ((xs.filter keep).map N.msg))) :
    Together u x d (Batch.pass t (xs.map N.msg)) := by
  have old : x ∉ addedUsers ((xs.filter keep).map N.msg) := by
    intro mem
    obtain ⟨_,hz,add⟩ := mem_addedUsers.mp mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨inList,yes⟩ := List.mem_filter.mp ha
    exact last a inList yes add
  have base : u ∉ addedUsers ((xs.filter keep).map N.msg) := by
    intro mem
    obtain ⟨_,hz,add⟩ := mem_addedUsers.mp mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact (fixed a (List.mem_filter.mp ha).1).1 add
  refine stay_near (near.of_pass base old) ?_ ?_
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact fixed a ha
  · intro z hz rem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    by_cases yes : keep a = true
    · exact near.live.2 (pass_removed_absent _ (mem_removedUsers.mpr
        ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨ha,yes⟩),rem⟩) old)
    exact (skip a ha (Bool.eq_false_iff.mpr yes)).stays rem

theorem filtered_for (ready : Ready u t) (sorted : xs.SortedLT)
    (fixed : ∀ j ∈ xs, Fixed u (N.msg j))
    (skip : ∀ j ∈ xs, keep j = false → MaySkip N M x keep xs j)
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
      (fun a ha no ↦ (skip a (List.mem_cons_of_mem _ ha) no).tail)
    rw [List.filter_cons] at near
    split at near
    · exact step near
    rename_i no
    have miss := skip j List.mem_cons_self (Bool.eq_false_iff.mpr no)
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
    · refine (no_later_join (xs := j :: xs) (keep := keep) fixed skip ?_ ?_).shared
      · intro a ha yes add
        rcases List.mem_cons.mp ha with rfl|ha
        · exact no yes
        exact later ⟨a,ha,yes,add⟩
      rw [List.filter_cons,ite_eq_right no]
      exact near

end Proofs.BeeKEM.Security.Proximity
