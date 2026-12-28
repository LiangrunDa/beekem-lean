module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostSplit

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

def mark (p : Directory.Id M) (v : Frame M) := if address v = p then 1 else 0

theorem note_one (le : n ≤ Q) {y : Fin M} {p : Head.Note (Fin M) Unit}
    (mem : p ∈ Meta.papers tr n y) :
    Head.Fan.cost (fun f ↦ if (f.signer,f.seq) = (p.signer,p.seq) then 1 else 0)
      (Meta.allPapers tr n) = 1 := by
  have scope := Meta.paper_scope tr le y
  obtain ⟨small,who,_⟩ := scope.readback (tr.base n).state.hist.dag p mem
  rw [Meta.flatten_cost, Finset.sum_eq_single y]
  · let test := fun j : ℕ ↦ if j = p.seq then 1 else 0
    have same : Head.Fan.cost (fun f ↦ if (f.signer,f.seq) = (p.signer,p.seq) then 1 else 0)
        (Meta.papers tr n y) = ((Meta.papers tr n y).map Head.Note.seq |>.map test).sum := by
      rw [Head.Fan.cost,List.map_map]
      apply congrArg List.sum
      refine List.map_congr_left fun f hf ↦ ?_
      have eq := (scope.readback (tr.base n).state.hist.dag f hf).2.1
      simp [eq,who,test]
    rw [same,scope.sequence,List.map_reverse,List.sum_reverse,
      ← List.sum_toFinset _ List.nodup_range]
    simp [test,small]
  · intro z _ ne
    rw [Head.Fan.cost]
    have zero (f : Head.Note (Fin M) Unit) (hf : f ∈ Meta.papers tr n z) :
        (if (f.signer,f.seq) = (p.signer,p.seq) then (1 : ℕ) else 0) = 0 := by
      have signer := ((Meta.paper_scope tr le z).readback (tr.base n).state.hist.dag f hf).2.1
      simp [signer,who,ne]
    exact List.sum_eq_zero (fun _ h ↦ by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      exact zero _ hf)
  simp

theorem main_one (le : n ≤ Q) (early : q.val < n) (pub : tr.Posted q a) :
    Meta.accumulate tr n (fun j b ↦
      if (Meta.causal tr j b).name = (Meta.causal tr q a).name then 1 else 0) = 1 := by
  let i := (tr.idx q).state.hist.rank
  let test := fun k : ℕ ↦ if k = i then 1 else 0
  have same (j : Fin Q) (_ : j.val < n) (b : Variants.C1.Event (Fin M)) (post : tr.Posted j b) :
      (if (Meta.causal tr j b).name = (Meta.causal tr q a).name then 1 else 0) =
        test (tr.idx j).state.hist.rank := by
    by_cases hit : (Meta.causal tr j b).name = (Meta.causal tr q a).name
    · obtain ⟨rfl,rfl⟩ := publication_unique tr post pub hit
      simp [test,i]
    have diff : (tr.idx j).state.hist.rank ≠ i := by
      intro eq
      have key : j = q := Option.some.inj
        ((tr.birth post).symm.trans ((congrArg (Birth.lookup tr.flags) eq).trans (tr.birth pub)))
      subst j
      change (tr.idx q).event (tr.cmd q) = some b at post
      change (tr.idx q).event (tr.cmd q) = some a at pub
      obtain rfl := Option.some.inj (post.symm.trans pub)
      contradiction
    simp [test,hit,diff]
  rw [sum_congr tr (g := fun j _ ↦ test (tr.idx j).state.hist.rank) le same,
    ← Meta.by_rank tr le test]
  have seen : i ∈ (tr.base n).state.hist.seen := (Meta.audience tr le early pub).1
  simp [test,seen]

theorem silent (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (n : ℕ) :
    Meta.accumulate tr n (fun _ _ ↦ 0) = 0 := by
  unfold Meta.accumulate
  induction (List.finRange Q).take n with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases (tr.idx q).event (tr.cmd q) <;> rfl

theorem zeros {α : Type} (xs : List α) : (xs.map fun _ ↦ (0:ℕ)).sum = 0 := by
  induction xs <;> simp_all

theorem once (le : n ≤ Q) {v : Frame M}
    (made : Meta.Produced tr W n key group main aux v) :
    Meta.accumulate tr n (piece tr W n key group main aux (mark (address v))) = 1 := by
  rw [split_total tr le]
  rcases made with ⟨q,early,a,pub,rfl⟩ | ⟨q,early,y,j,rs,_,added,rfl⟩
  · change Meta.accumulate tr n (fun j b ↦
      if (Sum.inl (Meta.causal tr j b).name : Directory.Id M) = Sum.inl (Meta.causal tr q a).name
      then 1 else 0) + Head.Fan.cost (fun f ↦
        if (Sum.inr (f.signer,f.seq) : Directory.Id M) = Sum.inl (Meta.causal tr q a).name
        then 1 else 0) _ = _
    simp only [Sum.inl.injEq,reduceCtorEq,ite_false,Head.Fan.cost,zeros,Nat.add_zero]
    exact main_one tr le early pub
  let p := Meta.issued tr q y rs
  have atStep : p ∈ (Meta.afterStation tr q y).files := by rw [added]; exact .head _
  have seen := Meta.retain tr (show q.val+1 ≤ n from early) le y atStep
  change Meta.accumulate tr n (fun j b ↦
      if (Sum.inl (Meta.causal tr j b).name : Directory.Id M) = Sum.inr (p.signer,p.seq)
      then 1 else 0) + Head.Fan.cost (fun f ↦
        if (Sum.inr (f.signer,f.seq) : Directory.Id M) = Sum.inr (p.signer,p.seq)
        then 1 else 0) _ = _
  simp only [Sum.inr.injEq,reduceCtorEq,ite_false,silent,Nat.zero_add]
  exact note_one tr le seen

end BeeKEMVariants.Dynamic.Delivery.Accounting
