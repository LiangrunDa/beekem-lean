module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedOrder

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

structure Posted (s : Ledger.State U) (p : Population U w r) (u : Fin w ↪ ℕ)
    (K : Fin r → View) (num : Fin r → ℕ) (X : Input r w) (i : Fin r) (j : ℕ) : Prop where
  index : s.index (p.a i) (num i) = some j
  event : s.hist.event j = .update (p.a i)
  past : s.hist.dag.past j = K i ∪ (X i).map u

theorem Posted.later {i : Fin r} (pub : Posted s p u K' num X i j) (le : Ledger.Progress s t) :
    Posted t p u K' num X i j := by
  have hit := (Ledger.index_sound pub.index).1
  exact ⟨le.index pub.index,(le.hist.event _ hit).trans pub.event,
    (le.hist.past _ hit).trans pub.past⟩

def announcements (p : Population U w r) (order : List (Fin r)) :=
  order.map fun i ↦ Request.update (p.a i)

structure SentAll (s : Ledger.State U) (p : Population U w r) (u : Fin w ↪ ℕ)
    (K : Fin r → View) (num : Fin r → ℕ) (X : Input r w) (order : List (Fin r)) : Prop where
  accepted : Accepted s (announcements p order)
  atRow : ∀ l i rest, order = l ++ i :: rest →
    Ledger.plan (Ledger.run s (announcements p l)) (.update (p.a i)) = .publish (.update (p.a i)) ∧
    Posted (Ledger.run s (announcements p order)) p u K num X i (s.hist.rank + l.length)
  rank : (Ledger.run s (announcements p order)).hist.rank = s.hist.rank + order.length
  small : Small (Ledger.run s (announcements p order)).hist
  untouched : ∀ z, (∀ i ∈ order, z ≠ p.a i) →
    (Ledger.run s (announcements p order)).hist.inbox z = s.hist.inbox z

theorem send_all (own : s.owner = some p.root) (small : Small s.hist) (once : order.Nodup)
    (pre : ∀ i ∈ order, Chosen s.hist p u K' X Y i)
    (next : ∀ i ∈ order, s.count (p.a i) + 1 = num i) :
    SentAll s p u K' num X order := by
  induction order generalizing s with
  | nil =>
    refine ⟨.nil _,?_,rfl,small,fun _ _ ↦ rfl⟩
    intro l i rest eq
    simp at eq
  | cons i order ih =>
    obtain ⟨miss,unique⟩ := List.nodup_cons.mp once
    have first := pre i (List.mem_cons_self ..)
    have one := first.pair.trial own (next i (List.mem_cons_self ..))
    let t := sent s (p.a i)
    have le : Ledger.Progress s t := Ledger.step_progress _ _
    have hist : t.hist = s.hist.publish (.update (p.a i)) := one.history
    have box (z) (ne : z ≠ p.a i) : t.hist.inbox z = s.hist.inbox z := by
      rw [hist,History.publish_other _ _ ne]
    have ne (j) (hj : j ∈ order) : j ≠ i := fun eq ↦ miss (eq ▸ hj)
    have others (j) (hj : j ∈ order) : Chosen t.hist p u K' X Y j :=
      (pre _ (List.mem_cons_of_mem _ hj)).later le.hist
        (box _ (p.aa_ne (ne j hj))) (box _ (Ne.symm (p.sep.disjoint _ _)))
    have numbers (j) (hj : j ∈ order) : t.count (p.a j) + 1 = num j := by
      have eq : t.count (p.a j) = s.count (p.a j) := by
        rw [Ledger.State.count,Ledger.State.count,le.owner own,own,hist]
        simp [History.count_publish,Event.author,p.aa_ne (ne j hj)]
      rw [eq]
      exact next _ (List.mem_cons_of_mem _ hj)
    have now : Small t.hist := by rw [hist]; exact small.pass (fun _ ↦ nofun)
    have add : t.hist.rank = s.hist.rank+1 := by rw [hist,History.publish_rank]
    have done := ih (le.owner own) now unique others numbers
    refine ⟨.cons (by rw [one.issued]; nofun) done.accepted,?_,?_,done.small,?_⟩
    · intro left j rest eq
      cases left with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        have row : Posted t p u K' num X i s.hist.rank := ⟨one.index,one.event,one.past⟩
        exact ⟨one.issued,row.later (Ledger.run_progress t (announcements p order))⟩
      | cons k left =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        obtain ⟨step,row⟩ := done.atRow _ _ _ tail
        rw [List.length_cons,show s.hist.rank+(left.length+1) = t.hist.rank+left.length by omega]
        exact ⟨step,row⟩
    · change (Ledger.run t (announcements p order)).hist.rank = _
      rw [done.rank,List.length_cons]
      omega
    intro z far
    exact (done.untouched z (fun j h ↦ far j (List.mem_cons_of_mem _ h))).trans
      (box _ (far _ (List.mem_cons_self ..)))

end BeeKEMVariants.Dynamic.D1LocalShared
