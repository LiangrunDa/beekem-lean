module

public import Proofs.BeeKEM.Security.LiveGrowingFork

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open Wave

variable {U : Type} {P : Suite} {a b : U} {xs : List U} {v : View} {e : Nat}

def exchange (a b : U) (xs : List U) (e : Nat) :=
  sendTo a (e+1) (b :: xs) ++ sendTo b 1 (a :: xs)

def exchangeLog (a b : U) (xs : List U) (e : Nat) :=
  deliveries a (e+1) (b :: xs) ++ deliveries b 1 (a :: xs)

def firstPhase (a b : U) (xs : List U) :=
  setup a b xs ++ pair a b (xs.length+4) ++ exchange a b xs (xs.length+4)

def firstLog (a b : U) (xs : List U) :=
  setupLog a b xs ++ pairLog a b (xs.length+4) ++ exchangeLog a b xs (xs.length+4)

variable [DecidableEq U] {g : Public.Group U P} (I : Public.Inputs U P) (k : Nat)

structure Joined (a b : U) (xs : List U) (v : View) (e : Nat) (g : Public.Group U P) : Prop
    extends Parallel (a :: b :: xs) v e g where
  distinct : (a :: b :: xs).Nodup
  sync : ∀ x ∈ a :: b :: xs, g.inbox x = g.seen

theorem join (h : Pending a b xs v e g) :
    ∃ d, Run I k (some g, used a b e) (exchange a b xs e)
      (some d, used a b e) (exchangeLog a b xs e) ∧ Joined a b xs v e d := by
  have distinct := List.nodup_cons.mp h.distinct
  have second := List.nodup_cons.mp distinct.2
  have skip : (a :: xs).Nodup :=
    List.nodup_cons.mpr ⟨fun mem ↦ distinct.1 (List.mem_cons_of_mem _ mem), second.2⟩
  have left (x : U) (mem : x ∈ b :: xs) : g.ready x e = true :=
    h.toFixed.ready (List.mem_cons_of_mem _ mem) h.firstMem h.left (h.freshA x mem)
  let d := spread g e h.firstMem (b :: xs)
  have mid : Parallel (a :: b :: xs) v e d := h.toParallel.spread h.firstMem _
  have done := spread.run I k (used a b e) h.firstMem h.findA distinct.2 left
  have old : ∀ x, g.inbox x ⊆ d.inbox x := by
    intro x
    rw [show d.inbox x = _ from spread.inbox h.firstMem (b :: xs) x]
    split
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _
  have all (x : U) (mem : x ∈ a :: b :: xs) : e ∈ d.inbox x := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact old x h.mineA
    rw [show d.inbox x = _ from spread.inbox h.firstMem (b :: xs) x, ite_eq_left mem]
    exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have right (x : U) (mem : x ∈ a :: xs) : d.ready x (e+1) = true := by
    have inside : x ∈ a :: b :: xs := by simp at mem ⊢; tauto
    apply mid.toFixed.ready inside mid.secondMem mid.right
    rw [show d.inbox x = _ from spread.inbox h.firstMem (b :: xs) x]
    split
    · rw [Finset.mem_union, DAG.atEvent, h.left, Finset.mem_insert]
      exact fun hm ↦ hm.elim (h.freshB _ mem)
        (fun a ↦ a.elim (Nat.succ_ne_self _) h.outside)
    · exact h.freshB _ mem
  have find : d.index b 1 = some (e+1) :=
    (spread.index h.firstMem (b :: xs) b 1).trans h.findB
  have both := spread.run I k (used a b e) mid.secondMem find skip right
  let z := spread d (e+1) mid.secondMem (a :: xs)
  have post : Parallel (a :: b :: xs) v e z := mid.spread mid.secondMem _
  refine ⟨z, done.append both, post, h.distinct, ?_⟩
  intro x hx
  have keep : d.inbox x ⊆ z.inbox x := by
    rw [show z.inbox x = _ from spread.inbox mid.secondMem (a :: xs) x]
    split
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _
  have last : e+1 ∈ z.inbox x := by
    by_cases eq : x = b
    · subst x
      exact keep (old b h.mineB)
    have mem : x ∈ a :: xs := by simpa [eq] using hx
    rw [show z.inbox x = _ from spread.inbox mid.secondMem (a :: xs) x, ite_eq_left mem]
    exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  apply Finset.Subset.antisymm (z.sub _)
  rw [post.whole]
  exact Finset.insert_subset last (Finset.insert_subset (keep (all x hx)) (post.received x hx))

theorem first (good : (a :: b :: xs).Nodup) :
    ∃ v d, Run I k (none, ∅) (firstPhase a b xs)
      (some d, used a b (xs.length+4)) (firstLog a b xs) ∧ Joined a b xs v (xs.length+4) d := by
  obtain ⟨g, setup, ready⟩ := prepare I k good
  obtain ⟨p, send, pending⟩ := fork I k ready
  obtain ⟨d, exchange, received⟩ := join I k pending
  exact ⟨_, _, (setup.append send).append exchange, received⟩

end Proofs.BeeKEM.Security.Live.Growing
