module

public import Proofs.BeeKEMVariants.D1.History.LocalSizeCounts

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalSize

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {w r n k c b M Q : ℕ} {a x : U}
    {p : Population U w r} {s : Ledger.State U} {X Y : Input r w}
    {qs : List (Request U)} {A α β γ : Type}

def Bounded (N : ℕ) : Request U → Prop
  | .create _ xs => xs = []
  | .deliver _ j _ | .challenge _ j | .reveal _ j => 0 < j ∧ j ≤ N
  | _ => True

theorem author (s : Ledger.State U) (x : U) : s.count x ≤ s.hist.seen.card+1 := by
  rw [Ledger.State.count]
  cases s.owner with
  | none => exact Nat.zero_le _
  | some o => exact s.hist.count_le o x

theorem indexed (hit : s.index a k = some n) : 0 < k ∧ k ≤ s.hist.seen.card + 1 := by
  obtain ⟨o,_,idx⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨lo,hi⟩ := History.index_bounds idx
  exact ⟨(Nat.zero_le _).trans_lt lo,hi.trans (s.hist.count_le o a)⟩

theorem first {q : Request U} (ok : Ledger.plan s q ≠ .deny) (le : s.hist.seen.card+1 ≤ n) :
    Bounded n q := by
  have aux {a : U} {k i : ℕ} (hit : s.index a k = some i) :
      0 < k ∧ k ≤ n := ⟨(indexed hit).1,(indexed hit).2.trans le⟩
  cases q with
  | create u xs =>
    rw [Ledger.plan] at ok
    split at ok
    · rename_i yes
      exact (Policy.create_iff.mp yes).2
    · exact (ok rfl).elim
  | deliver a k x =>
    rw [Ledger.plan] at ok
    cases found : Ledger.delivery s a k x with
    | none => rw [found] at ok; exact (ok rfl).elim
    | some i => exact aux (Ledger.delivery_iff.mp found).1
  | challenge a k | reveal a k =>
    rw [Ledger.plan] at ok
    cases found : Ledger.fetch s a k with
    | none => rw [found] at ok; exact (ok rfl).elim
    | some i => exact aux (Ledger.fetch_iff.mp found).1
  | _ => trivial

theorem accepted (ok : Accepted s qs) (le : (Ledger.run s qs).hist.seen.card+1 ≤ n) :
    ∀ q ∈ qs, Bounded n q := by
  induction ok with
  | nil => simp
  | @cons s q qs ok _ ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first ok ((Nat.succ_le_succ (Finset.card_le_card
        (Ledger.run_extends s (r :: qs)).seen)).trans le)
    exact ih le _ mem

variable (d : Schedule p)

theorem numbers (i : Fin r) : 0 < d.num i ∧ d.num i ≤ posts w r+1 := by
  have eq := (Ledger.valid_run (Ledger.valid_init p.root) d.initial).reachable.rank_eq
  change (execute p d.initial).hist.rank = (execute p d.initial).hist.seen.card+1 at eq
  rw [d.count] at eq
  have := author (execute p d.initial) (p.a i)
  have := i.isLt
  unfold Schedule.num posts
  omega

theorem requests_bounded (X Y : Input r w) :
    ∀ q ∈ d.requests X Y, Bounded (posts w r + 1) q := by
  have pre : (d.initial ++ d.loading X Y).IsPrefix (d.requests X Y) :=
    ⟨tests p d.num (List.finRange r),rfl⟩
  have before := accepted (d.allowed.append (d.loading_ok X Y).1.accepted)
    (Nat.succ_le_succ (prefix_counts d pre).2.2.1)
  intro q mem
  rcases List.mem_append.mp mem with head | tail
  · exact before _ head
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp tail
  simp only [probe,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · trivial
  exact numbers d i

theorem prefix_counters (pre : qs.IsPrefix (d.requests X Y)) :
    let t := execute p qs
    (∀ i ∈ t.hist.seen, 0 < i ∧ i ≤ posts w r) ∧
    (∀ x, t.count x ≤ posts w r + 1) ∧
    (∀ a k j, t.index a k = some j →
      0 < k ∧ k ≤ posts w r + 1 ∧ 0 < j ∧ j ≤ posts w r) := by
  let t := execute p qs
  have bound := (prefix_counts d pre).2.2.1
  have seen (i) (hi : i ∈ t.hist.seen) : 0 < i ∧ i ≤ posts w r := by
    have hi := (Ledger.valid_run (Ledger.valid_init p.root) qs).reachable.index hi
    exact ⟨hi.1,hi.2.trans bound⟩
  refine ⟨seen,fun x ↦ (author t x).trans (Nat.succ_le_succ bound),?_⟩
  intro a k j hit
  obtain ⟨lo,hi⟩ := indexed hit
  obtain ⟨o,_,key⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨lo,hi.trans (Nat.succ_le_succ bound),seen _ (History.index_sound key).1⟩

end BeeKEMVariants.Dynamic.D1LocalSize
