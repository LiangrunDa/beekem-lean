module

public import Proofs.BeeKEM.Security.LiveAdaptiveOnline

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (lock : U → Bool) (read : Choice U P n)

def window (c : U → Nat) (tree : Tree U P) (g : Public.Group U P)
    (e j : Nat) (hs : List (Response U P n)) :
    List U → List (Query U) × List (Response U P n)
  | [] => ([], [])
  | u :: us =>
    let ack : Response U P n := .inl (.published (c u) (Round.entry I g u))
    let ask := lock u || read u (c u) (hs ++ [ack])
    let item := if ask then Query.challenge u (c u) e else Query.reveal u (c u)
    let value := if ask then returned out t w j u e tree else out ⟨u,e,tree⟩
    let rep : Response U P n := .inr (some value)
    let next := window c tree (Round.post I g u) (e + 1) (if ask then j + 1 else j)
      (hs ++ [ack, rep]) us
    (.update u e :: item :: next.1, ack :: rep :: next.2)

variable {us : List U} {v : View} {g : Public.Group U P} {used : Finset (U × Nat)}
    {tree : Tree U P} {c : U → Nat}

theorem window_replay (j : Nat) (hs : List (Response U P n))
    (wait : Round.Waiting v tree g used us) (counter : ∀ u ∈ us, g.count u + 1 = c u) :
    let z := online I k out t w lock read (some g, used) j hs (send c us)
    let pair := window I out t w lock read c tree g g.rank j hs us
    record I k (some g, used) z.1 = pair.1 ∧ z.2 = hs ++ pair.2 := by
  induction us generalizing g used j hs with
  | nil => exact ⟨rfl, (List.append_nil _).symm⟩
  | cons u us ih =>
    have cnt (x : U) (mem : x ∈ us) : (Round.post I g u).count x + 1 = c x := by
      have ne : x ≠ u := fun eq ↦ (List.nodup_cons.mp wait.distinct).1 (eq ▸ mem)
      exact (congrArg Nat.succ (other_count ne (Round.message I g u))).trans
        (counter x (List.mem_cons_of_mem _ mem))
    have rank : (Round.post I g u).rank = g.rank+1 := nextId_insert _
    have eq : send c (u :: us) = .update u :: .challenge u (c u) :: send c us := rfl
    let ack : Response U P n := .inl (.published (g.count u+1) (Round.entry I g u))
    let next (b : Bool) : Response U P n :=
      .inr (some (if b then returned out t w j u g.rank tree else out ⟨u,g.rank,tree⟩))
    have step (b : Bool) := ih (if b then j+1 else j) (hs ++ [ack, next b]) (wait.next I) cnt
    have reveal : I.plain k (some (Round.post I g u), used) (.reveal u (g.count u+1)) =
        I.plain k (some (Round.post I g u), used) (.challenge u (g.count u+1)) := rfl
    cases act : (lock u || read u (g.count u+1) (hs ++ [ack])) with
    | false =>
      have go := step false
      simp only [eq, online, choose, window, ← counter u List.mem_cons_self, wait.publish I k,
        Public.responseAt, Sum.map_inl, id_eq, act, Bool.false_eq_true, ↓reduceIte, reveal,
        wait.challenge I k, Sum.map_inr, Option.map_some, Request.cost, Nat.add_zero,
        Round.address, wait.prior u List.mem_cons_self, record, Request.record,
        ack, next, rank, List.append_assoc, List.cons_append, List.nil_append] at go ⊢
      exact ⟨congrArg (List.cons _) (congrArg (List.cons _) go.1), go.2⟩
    | true =>
      have go := step true
      simp only [eq, online, choose, window, ← counter u List.mem_cons_self, wait.publish I k,
        Public.responseAt, Sum.map_inl, id_eq, act, ↓reduceIte,
        wait.challenge I k, Sum.map_inr, Option.map_some, Request.cost, Nat.add_zero,
        Round.address, wait.prior u List.mem_cons_self, record, Request.record,
        ack, next, rank, List.append_assoc, List.cons_append, List.nil_append] at go ⊢
      exact ⟨congrArg (List.cons _) (congrArg (List.cons _) go.1), go.2⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
