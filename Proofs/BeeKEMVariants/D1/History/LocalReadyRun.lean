module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyMatrix

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Fin r → Finset (Fin w)} {order : List (Fin r)} {num : Fin r → ℕ}

theorem accepted_cons {q : Request U} {qs : List (Request U)} :
    Accepted s (q :: qs) ↔ Ledger.plan s q ≠ .deny ∧ Accepted (Ledger.step s q) qs := by
  constructor
  · intro h
    cases h with
    | cons ok next => exact ⟨ok,next⟩
  exact fun h ↦ .cons h.1 h.2

theorem accepted_append {qs more : List (Request U)} :
    Accepted s (qs ++ more) ↔ Accepted s qs ∧ Accepted (Ledger.run s qs) more := by
  induction qs generalizing s with
  | nil => exact ⟨fun h ↦ ⟨.nil _,h⟩,And.right⟩
  | cons q qs ih =>
    rw [List.cons_append,accepted_cons,accepted_cons (q := q) (qs := qs),ih,and_assoc]
    rfl

theorem Trial.trace_iff {X Y : Finset (Fin w)} (test : Trial s K R u a b k X Y) :
    Accepted s (probe a b k) ↔ X ⊆ Y := by
  refine ⟨fun yes ↦ ?_,test.trace⟩
  have tail := (accepted_cons.mp yes).2
  have ok := (accepted_cons.mp tail).1
  change Ledger.plan (sent s a) _ ≠ .deny at ok
  by_contra no
  rw [test.decision,ite_eq_right no] at ok
  exact ok rfl

def tests (p : Population U w r) (num : Fin r → ℕ) (order : List (Fin r)) :=
  order.flatMap fun i ↦ probe (p.a i) (p.b i) (num i)

omit [DecidableEq U] in
theorem tests_length (p : Population U w r) (num : Fin r → ℕ) (order : List (Fin r)) :
    (tests p num order).length = 2*order.length := by
  induction order with
  | nil => rfl
  | cons i order ih =>
    change (probe _ _ _ ++ tests p num order).length = _
    rw [List.length_append,ih,List.length_cons,show (probe _ _ _).length = 2 from rfl]
    omega

structure Observation (s : Ledger.State U) (p : Population U w r) (u : Fin w ↪ ℕ)
    (K : Fin r → View) (num : Fin r → ℕ) (X Y : Fin r → Finset (Fin w)) (i : Fin r) : Prop where
  chosen : Chosen s.hist p u K X Y i
  trial : Trial s (K i) (team p i) u (p.a i) (p.b i) (num i) (X i) (Y i)

structure Results (s : Ledger.State U) (p : Population U w r) (u : Fin w ↪ ℕ)
    (K : Fin r → View) (num : Fin r → ℕ) (X Y : Fin r → Finset (Fin w))
    (order : List (Fin r)) : Prop where
  atRow : ∀ l i rest, order = l ++ i :: rest →
    Observation (Ledger.run s (tests p num l)) p u K num X Y i
  all : Accepted s (tests p num order) ↔ ∀ i ∈ order, X i ⊆ Y i
  rank : (Ledger.run s (tests p num order)).hist.rank = s.hist.rank + order.length
  small : Small (Ledger.run s (tests p num order)).hist

theorem second_phase (own : s.owner = some p.root) (small : Small s.hist) (once : order.Nodup)
    (pre : ∀ i ∈ order, Chosen s.hist p u K' X Y i)
    (next : ∀ i ∈ order, s.count (p.a i) + 1 = num i) :
    Results s p u K' num X Y order := by
  induction order generalizing s with
  | nil =>
    refine ⟨?_,⟨fun _ _ bad ↦ by contradiction,fun _ ↦ .nil _⟩,rfl,small⟩
    intro l i rest eq
    simp at eq
  | cons i order ih =>
    obtain ⟨miss,unique⟩ := List.nodup_cons.mp once
    have first := pre i (List.mem_cons_self ..)
    have one := first.pair.trial own (next i (List.mem_cons_self ..))
    let q := probe (p.a i) (p.b i) (num i)
    let t := finish s (p.a i) (p.b i) (num i)
    have le : Ledger.Progress s t := Ledger.run_progress s q
    have ne (j) (hj : j ∈ order) : j ≠ i := fun eq ↦ miss (eq ▸ hj)
    have others (j) (hj : j ∈ order) : Chosen t.hist p u K' X Y j :=
      (pre _ (List.mem_cons_of_mem _ hj)).later le.hist
        (one.other (p.aa_ne (ne j hj)) (p.sep.disjoint _ _))
        (one.other (Ne.symm (p.sep.disjoint _ _)) (p.bb_ne (ne j hj)))
    have numbers (j) (hj : j ∈ order) : t.count (p.a j) + 1 = num j := by
      rw [show t.count (p.a j) = _ from one.count own (p.aa_ne (ne j hj))]
      exact next _ (List.mem_cons_of_mem _ hj)
    have result := ih (le.owner own) (one.small small) unique others numbers
    have split : tests p num (i :: order) = q ++ tests p num order := rfl
    refine ⟨?_,?_,?_,?_⟩
    · intro left j rest eq
      cases left with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨first,one⟩
      | cons k left =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        change Observation (Ledger.run s (q ++ tests p num left)) _ _ _ _ _ _ _
        rw [Ledger.run_append]
        exact result.atRow _ _ _ tail
    · rw [split,accepted_append,show Accepted s q ↔ _ from one.trace_iff]
      change (X i ⊆ Y i ∧ Accepted t (tests p num order)) ↔ _
      rw [result.all,List.forall_mem_cons]
    · rw [split,Ledger.run_append,show Ledger.run s q = t from rfl,result.rank,
        show t.hist.rank = _ from one.rank,List.length_cons]
      omega
    rw [split,Ledger.run_append]
    exact result.small

end BeeKEMVariants.Dynamic.D1LocalReady
