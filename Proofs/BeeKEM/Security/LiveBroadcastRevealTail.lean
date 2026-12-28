module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

def ledger (a : User m) : Nat → Finset (User m × Nat)
  | 0 => ∅
  | d+1 => insert (a,d+2) (ledger a d)

theorem after (a : User m) (d c : Nat) (lt : d+1 < c) : (a,c) ∉ ledger a d := by
  induction d with
  | zero => simp [ledger]
  | succ d ih =>
    have ne : c ≠ d+2 := by omega
    simp [ledger, ne, ih (by omega)]

section

variable (used : Finset (U × Nat))

theorem performs (xs : List (Request U)) (tail : Wave.Tail U P n)
    (free : ∀ r ∈ xs, available used r) (endFree : ∀ hs, separate used (tail hs))
    (hs : List (Response U P n)) :
    separate used (perform tail xs hs) := by
  induction xs generalizing hs with
  | nil => exact endFree _
  | cons r xs ih =>
    exact ⟨free _ List.mem_cons_self, fun _ ↦ ih (fun _ h ↦ free _ (List.mem_cons_of_mem _ h)) _⟩

theorem start (a b : U) (xs : List U) (p : Nat) (watch : Watch) :
    ∀ r ∈ RepeatedRecovery.setup a b p watch xs, available used r := by
  have baseSafe (j : Nat) : ∀ r ∈ warm a (observe p watch) j, available used r := by
    induction j with
    | zero => simp [warm,available]
    | succ j ih =>
      rw [warm]
      simp only [List.forall_mem_append]
      refine ⟨⟨ih, ?_⟩,?_⟩
      · simp [available]
      split <;> simp [available]
  induction xs with
  | nil =>
    simp only [RepeatedRecovery.setup, base, List.forall_mem_append]
    refine ⟨⟨baseSafe _, ?_⟩,?_⟩
    · simp [added, sendTo, available]
    · simp [Growing.sent, sendTo, available]
  | cons x xs ih =>
    rw [RepeatedRecovery.setup, List.forall_mem_append]
    refine ⟨ih, ?_⟩
    intro r hit
    rcases List.mem_cons.mp hit with rfl | rest
    · trivial
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp rest
    trivial

theorem late (us : List U) (s : Adaptive.Individual.Plan U d) :
    ∀ r ∈ Adaptive.Individual.finish us s, available used r := by
  intro r hit
  rcases List.mem_append.mp hit with left | right
  · obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp left
    obtain rfl := (List.mem_replicate.mp mem).2
    trivial
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
    trivial

end

variable (z : Outcome a)

theorem front :
    ∀ r ∈ z.first, available (ledger a (z.early+1)) r := by
  simp only [Warm.Outcome.first, Adaptive.initial, List.forall_mem_append]
  refine ⟨start _ _ _ _ _ _, ?_, ?_⟩
  · intro r hit
    obtain ⟨u,_,mem⟩ := List.mem_flatMap.mp hit
    rcases List.mem_cons.mp mem with rfl | rest
    · trivial
    obtain rfl := List.mem_singleton.mp rest
    change (u,counter a (target z.early z.last.others.length) u) ∉ _
    by_cases own : u = a
    · subst u
      simp only [counter, ↓reduceIte]
      apply after
      unfold target
      omega
    · intro mem
      generalize z.early+1 = s at mem
      generalize counter a (target z.early z.last.others.length) u = c at mem
      induction s with
      | zero => simp [ledger] at mem
      | succ s ih => exact ih (by simpa [ledger,own] using mem)
  · intro r hit
    obtain ⟨⟨u,i⟩,_,mem⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    trivial

theorem tail (vote : Bool → Bool) (hs : List (Response (User m) P (n+1))) :
    separate (ledger a (z.early+1)) (z.tail vote z.early hs) := by
  apply performs
  · intro r hit
    exact front z r (List.mem_of_mem_drop hit)
  · intro ys
    apply performs
    · have ok := Machine.correct P n a z.last.second z.last.others z.early z.last.late
        Warm.watch vote
      unfold Warm.Outcome.routine
      rw [ok.extend]
      exact late _ _ _
    · exact fun _ ↦ True.intro

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
