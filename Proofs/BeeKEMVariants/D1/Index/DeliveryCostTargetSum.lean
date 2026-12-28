module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostTargets

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery.Accounting

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M z n : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {W : Wire P} {key : Code Word}
    {group : Word} {main aux : Meta.Tags M}

open Head

def long (tr : Stage.Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (n i : ℕ) :=
  Fan.cost excess (notes tr n i)

def special (a : Event (Fin M)) := (Fan.directed a).toFinset.card

theorem special_le (a : Event (Fin M)) : special a ≤ 1 := by
  unfold special
  cases Fan.directed a <;> simp

theorem sum_allowance (h : History (Fin M)) (i : ℕ) :
    (∑ y, allowance h i y) = special (h.event i) * (h.dag.past i).card := by
  unfold allowance special
  cases Fan.directed (h.event i) <;> simp

theorem long_bound (le : n ≤ Q) (i : ℕ) :
    long tr n i ≤ special ((tr.base n).state.hist.event i) *
      ((tr.base n).state.hist.dag.past i).card := by
  rw [long,notes_cost,← sum_allowance,← Meta.requests_run tr n le]
  apply Finset.sum_le_sum
  intro y _
  rw [← triggered_cost]
  rcases triggered_form (i := i) (Head.Trace.start (Meta.token M) y tr.anchor)
      (Meta.requests tr n) with eq | ⟨p,eq,_,bound⟩
  · rw [eq]
    exact Nat.zero_le _
  rw [eq,Fan.cost,List.map_singleton,List.sum_singleton]
  exact bound

theorem count_sites (i : ℕ) (n : ℕ) :
    (notes tr n i).length ≤ (Fan.sites (Ledger.init tr.anchor) i (Meta.requests tr n)).length := by
  let ys := Fan.sites (Ledger.init tr.anchor) i (Meta.requests tr n)
  have size (ns : Notes M) : ns.length = Fan.cost (fun _ ↦ 1) ns := by simp [Fan.cost]
  have all : (Finset.univ.filter fun y ↦ y ∈ ys) = ys.toFinset := by ext; simp
  rw [size,notes_cost,Fan.total]
  calc
    _ ≤ ∑ y, if y ∈ ys then (1:ℕ) else 0 := by
      apply Finset.sum_le_sum
      intro y _
      rw [← triggered_cost]
      rcases triggered_form (i := i) (Head.Trace.start (Meta.token M) y tr.anchor)
          (Meta.requests tr n) with eq | ⟨p,eq,mem,_⟩
      · rw [eq]
        exact Nat.zero_le _
      rw [eq,ite_eq_left mem]
      exact le_rfl
    _ = _ := by
      rw [← Finset.sum_filter,all,Finset.sum_const,smul_eq_mul,Nat.mul_one,
        List.toFinset_card_of_nodup (Fan.sites_nodup ..)]

theorem count_bound (le : n ≤ Q) (prior : q.val < n) (pub : tr.Posted q a) :
    let i := (tr.idx q).state.hist.rank
    (notes tr n i).length ≤ (tr.frame q).n + (Meta.outside tr n i).card + special a := by
  let i := (tr.idx q).state.hist.rank
  have auth := (Head.Trace.tracked (Meta.token M) tr.anchor tr.anchor (Meta.requests tr n)).issued
  have price := Fan.budget auth i
  dsimp only at price
  obtain ⟨_,evt,num⟩ := Meta.audience tr le prior pub
  rw [Meta.requests_run tr n le, show (tr.base n).state.hist.event i = a from evt,
    show (Fan.audience (tr.base n).state.hist i).card = (tr.frame q).n from num] at price
  exact (count_sites tr i n).trans price

end BeeKEMVariants.Dynamic.Delivery.Accounting
