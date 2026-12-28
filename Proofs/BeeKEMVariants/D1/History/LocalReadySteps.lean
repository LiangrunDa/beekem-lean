module

public import Proofs.BeeKEMVariants.D1.Simulation.TransportReviewRoster

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

inductive Accepted : Ledger.State U → List (Request U) → Prop
  | nil (s : Ledger.State U) : Accepted s []
  | cons {s : Ledger.State U} {q : Request U} {qs : List (Request U)}
      (ok : Ledger.plan s q ≠ .deny) (tail : Accepted (Ledger.step s q) qs) :
      Accepted s (q :: qs)

theorem Accepted.append {as bs : List (Request U)} (left : Accepted s as)
    (right : Accepted (Ledger.run s as) bs) : Accepted s (as ++ bs) := by
  induction left with
  | nil => exact right
  | cons head _ ih => exact .cons head (ih right)

abbrev Ready (g : History U) (i : ℕ) (x : U) :=
  Policy.ready g.dag g.event g.seen g.inbox i x = true

abbrev Publish (o : U) (g : History U) (q : Request U) (e : Event U) :=
  Policy.publish g.dag g.event g.seen g.inbox o q = some e

inductive Route (o : U) : History U → History U → ℕ → ℕ → Prop
  | nil (g : History U) : Route o g g 0 0
  | publish {g : History U} {q : Request U} {e : Event U} (ok : Publish o g q e) : Route o g (g.publish e) 1 1
  | receive {g : History U} {i : ℕ} {x : U} (ok : Ready g i x) : Route o g (g.receive x i) 0 1
  | trans {g h f : History U} {n m k j : ℕ} (a : Route o g h n k) (b : Route o h f m j) :
      Route o g f (n+m) (k+j)

theorem Route.later (p : Route o g h n k) : g.Extends h := by
  induction p with
  | nil => exact .refl _
  | publish => exact History.publish_extends ..
  | receive => exact History.receive_extends ..
  | trans _ _ x y => exact x.trans y

theorem Route.rank (p : Route o g h n k) : h.rank = g.rank + n := by
  induction p with
  | nil => rfl
  | publish => exact History.publish_rank ..
  | receive => rfl
  | trans _ _ x y => rw [y,x,Nat.add_assoc]

theorem post (own : s.owner = some o) {q : Request U} (ok : Publish o s.hist q e) :
    Ledger.plan s q = .publish e := by
  have eq : Ledger.permit s q = some e := by
    rw [Ledger.permit,own]
    exact ok
  cases q <;> first | contradiction | unfold Ledger.plan; rw [eq]; rfl

theorem lookup (own : s.owner = some o) (known : i ∈ s.hist.seen) :
    ∃ k, s.index (s.hist.event i).author k = some i := by
  obtain ⟨k,eq⟩ := History.index_complete o known
  refine ⟨k,?_⟩
  rw [Ledger.State.index,own]
  exact eq

theorem accept (idx : s.index a k = some i) (ok : Ready s.hist i b) :
    Ledger.plan s (.deliver a k b) = .receive b i := by
  rw [Ledger.plan,Ledger.delivery_iff.mpr ⟨idx,ok⟩]
  rfl

theorem Route.real (p : Route o g h n k) (s : Ledger.State U)
    (own : s.owner = some o) (eq : s.hist = g) :
    ∃ qs, Accepted s qs ∧ qs.length = k ∧
      (Ledger.run s qs).owner = some o ∧ (Ledger.run s qs).hist = h := by
  induction p generalizing s with
  | nil => exact ⟨[],.nil _,rfl,own,eq⟩
  | @publish g q e ok =>
    subst g
    have hit := post own ok
    exact ⟨[q],.cons (by rw [hit]; nofun) (.nil _),rfl,
      Ledger.owner_mono _ own,Ledger.history_publish hit⟩
  | @receive g i x ok =>
    subst g
    obtain ⟨k,idx⟩ := lookup own (Policy.ready_mem ok)
    have hit := accept idx ok
    exact ⟨[.deliver _ k x],.cons (by rw [hit]; nofun) (.nil _),rfl,
      Ledger.owner_mono _ own,(Ledger.receive_origin hit).2.2.2.2.1⟩
  | trans _ _ ih ih' =>
    obtain ⟨as,one,na,first,phase⟩ := ih s own eq
    obtain ⟨bs,two,nb,second,endEq⟩ := ih' _ first phase
    refine ⟨as ++ bs,one.append two,?_,?_⟩
    · rw [List.length_append,na,nb]
    rw [Ledger.run_append]
    exact ⟨second,endEq⟩

theorem ready_of_full (known : i ∈ g.seen) (fresh : i ∉ g.inbox x)
    (sub : g.dag.past i ⊆ g.inbox x)
    (inside : Active g.dag g.event (insert i (g.inbox x)) x) :
    Ready g i x := by
  have eq : g.inbox x ∪ g.dag.atEvent i = insert i (g.inbox x) := by
    rw [DAG.atEvent,Finset.union_insert,Finset.union_eq_left.mpr sub]
  rw [Ready,Policy.ready,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  exact ⟨⟨known,fresh⟩,.inl (Bool.and_eq_true_iff.mpr
    ⟨Policy.active_iff.mpr (eq.symm ▸ inside),decide_eq_true sub⟩)⟩

theorem receive_full (known : i ∈ g.seen) (sub : g.dag.past i ⊆ g.inbox x) :
    (g.receive x i).inbox x = insert i (g.inbox x) := by
  rw [History.receive_inbox _ _ _ known,DAG.atEvent,Finset.union_insert,
    Finset.union_eq_left.mpr sub]

end BeeKEMVariants.Dynamic.D1LocalReady
