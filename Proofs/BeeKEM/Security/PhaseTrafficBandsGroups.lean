module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

abbrev Parts (m r : Nat) := Fin r → User m × Finset View

def Covers (z : Parts m r) (qs : List (Query (User m))) : Prop :=
  ∀ x v, Query.compromise x v ∈ qs → ∃ l, (z l).1 = x ∧ v ∈ (z l).2

def Grouped (r q k : Nat) (qs : List (Query (User m))) : Prop :=
  ∃ z : Parts m r, Covers z qs ∧ ∀ l, Joined q k qs (z l).1 (z l).2

theorem Grouped.of_card (q k : Nat) (bound : (Scan.leaks qs).toFinset.card ≤ r) :
    Grouped r q k qs := by
  let seen := (Scan.leaks qs).toFinset
  let code := seen.equivFin
  let z : Parts m r := fun i ↦ if h : i.val < seen.card then
      let p := (code.symm ⟨i.val,h⟩).val
      (p.1,{p.2})
    else (0,∅)
  refine ⟨z,?_,?_⟩
  · intro x v leak
    let p : seen := ⟨(x,v), List.mem_toFinset.mpr (Scan.mem_leaks.mpr leak)⟩
    let i := code p
    let j : Fin r := ⟨i.val, i.isLt.trans_le bound⟩
    have eq : z j = (x,{v}) := by
      have lt : j.val < seen.card := i.isLt
      rw [show z j = _ from dite_eq_left lt]
      change ((code.symm (code p)).val.1,{(code.symm (code p)).val.2}) = _
      rw [code.symm_apply_apply]
    exact ⟨j,by rw [eq],by simp only [eq,Finset.mem_singleton]⟩
  · intro l
    unfold z
    split
    · rename_i lt
      let p := code.symm ⟨l.val,lt⟩
      apply Joined.one
      exact Scan.mem_leaks.mp (List.mem_toFinset.mp p.property)
    · exact .empty

theorem Grouped.of_count (q k : Nat) (bound : (Scan.leaks qs).length ≤ r) :
    Grouped r q k qs :=
  .of_card q k ((Scan.leaks qs).toFinset_card_le.trans bound)

theorem Grouped.monotone (h : Grouped r q k qs) (le : r ≤ d) : Grouped d q k qs := by
  obtain ⟨z,cover,join⟩ := h
  refine ⟨fun l ↦ if lt : l.val < r then z ⟨l.val,lt⟩ else (0,∅),?_,?_⟩
  · intro x v leak
    obtain ⟨l,eq,hit⟩ := cover x v leak
    refine ⟨l.castLE le,?_⟩
    simp only [Fin.val_castLE,l.isLt,dite_eq_left]
    exact ⟨eq,hit⟩
  · intro l
    dsimp only
    split
    · exact join _
    · exact .empty

structure Sound (k : Nat) (qs : List (Query (User m))) (M : Mask m q) (z : Parts m r) : Prop where
  cover : Covers z qs
  real : ∀ l v, v ∈ (z l).2 → Query.compromise (z l).1 v ∈ qs
  fill : ∀ l, let L := held q k qs (z l).1 (z l).2
    ∀ a ∈ L, ∀ b ∈ L, ∀ i : Wide.Slot q, M.row i = true → a ≤ i.val+1 → i.val+1 ≤ b →
      Query.update (z l).1 (i.val+1) ∈ qs → i.val+1 ∈ L

def Enough (r k : Nat) (qs : List (Query (User m))) (M : Mask m q) : Prop :=
  ∃ z : Parts m r, Sound k qs M z

theorem Grouped.enough (h : Grouped r q k qs) (log : EntryLog g qs) (M : Mask m q) :
    Enough r k qs M := by
  obtain ⟨z,cover,join⟩ := h
  exact ⟨z,cover,fun l _ v ↦ (join l).leaks v,
    fun l a ha b hb _ _ ↦ (join l).interval log a ha b hb _⟩

theorem Enough.mono {M N : Mask m q} (h : Enough r k qs M) (lower : Neighborhood.Sub N M) :
    Enough r k qs N := by
  obtain ⟨z,ok⟩ := h
  exact ⟨z,ok.cover,ok.real,fun l a ha b hb i needed ↦ ok.fill l a ha b hb i (lower.2 i needed)⟩

def snapshots (qs : List (Query (User m))) (x : User m) : Finset View :=
  ((Scan.leaks qs).toFinset.filter fun p ↦ p.1 = x).image Prod.snd

theorem mem_snapshots : s ∈ snapshots qs x ↔ Query.compromise x s ∈ qs := by
  simp [snapshots,Finset.mem_image,Prod.exists,Scan.mem_leaks]

theorem Grouped.of_users (users : Finset (User m)) (size : users.card ≤ r)
    (contains : ∀ x v, Query.compromise x v ∈ qs → x ∈ users)
    (join : ∀ x ∈ users, Joined q k qs x (snapshots qs x)) : Grouped r q k qs := by
  let code := users.equivFin
  let z : Parts m users.card := fun i ↦
    let x := code.symm i
    (x.val,snapshots qs x.val)
  refine Grouped.monotone (r := users.card) ⟨z,?_,fun i ↦ join _ (code.symm i).property⟩ size
  intro x v leak
  let u : users := ⟨x,contains _ _ leak⟩
  refine ⟨code u,?_⟩
  simp only [z,code.symm_apply_apply]
  exact ⟨rfl,mem_snapshots.mpr leak⟩

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
