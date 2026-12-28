module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityIssued

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

section

variable {α β : Type} [DecidableEq α] (F : β → Finset α)

def gather : List β → Finset α
  | [] => ∅
  | p :: ps => F p ∪ gather ps

theorem mem_gather {a : α} {xs : List β} :
    a ∈ gather F xs ↔ ∃ p ∈ xs, a ∈ F p := by
  induction xs with
  | nil => simp [gather]
  | cons p ps ih => simp [gather,ih]

theorem gather_append (xs ys : List β) :
    gather F (xs ++ ys) = gather F xs ∪ gather F ys := by
  ext z
  simp only [mem_gather,List.mem_append,mem_union]
  exact ⟨fun ⟨p,h,mem⟩ ↦ h.imp (fun a ↦ ⟨p,a,mem⟩) (fun b ↦ ⟨p,b,mem⟩),
    fun h ↦ h.elim (fun ⟨p,a,mem⟩ ↦ ⟨p,.inl a,mem⟩) (fun ⟨p,b,mem⟩ ↦ ⟨p,.inr b,mem⟩)⟩

end

variable {α : Type} [DecidableEq α] (F : P.PK → Finset α)
    {v : BeeKEM.Sample (User m) P} {δ c j : Nat}
    {u : User m} {τ : Tape P}

theorem resolution_bound (unit : δ ≤ 1) {t : Tree (User m) P}
    (pf : t.Perfect) (issued : Security.Levels (Issued v) t)
    (cost : ∀ d ≤ t.depth, ∀ p, Issued v d p → (F p).card + δ ≤ 2^d) :
    (gather F t.resolve).card + δ ≤ 2^t.depth := by
  induction t with
  | leaf x p => simpa [Tree.resolve,Tree.depth,gather] using cost 0 le_rfl p issued
  | node l r vs il ir =>
    have left := il pf.1 issued.1 fun d le ↦ cost d (Nat.le_succ_of_le le)
    have right := ir pf.2.1 issued.2.1 fun d le ↦ cost d
      (Nat.le_succ_of_le (le.trans_eq pf.2.2.symm))
    have both : (gather F (l.resolve ++ r.resolve)).card + δ ≤ 2^(l.depth+1) := by
      rw [gather_append,pow_succ]
      rw [← pf.2.2] at right
      have le := card_union_le (gather F l.resolve) (gather F r.resolve)
      omega
    match vs with
    | [] | _ :: _ :: _ => exact both
    | [w] =>
      have bound := cost _ le_rfl w.pk (issued.2.2 w (List.mem_singleton_self _))
      simpa [Tree.resolve,gather] using bound
  | _ => simpa [Tree.resolve,Tree.depth,gather] using unit

theorem peers_bound (unit : δ ≤ 1) (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (lt : j < (v.net.materialize (v.net.dag.past c)).depth)
    (cost : ∀ d ≤ j, ∀ p, Issued v d p → (F p).card + δ ≤ 2^d) :
    (gather F (layerPeers (v.net.materialize (v.net.dag.past c)) u τ j)).card + δ ≤ 2^j := by
  have tree := issued_sibling mem u j
  obtain ⟨pf,eq⟩ := siblingAt_shape (materialize_fits v.net _).perfect u lt
  have bound := resolution_bound F unit pf tree (by rwa [eq])
  rw [eq] at bound
  unfold layerPeers Version.targets
  split
  · have one := cost 0 (Nat.zero_le _) _ (issued_dummy mem sent lt)
    simpa [gather] using one.trans (Nat.pow_le_pow_right (by decide) (Nat.zero_le j))
  exact bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
