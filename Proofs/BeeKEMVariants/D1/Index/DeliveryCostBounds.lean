module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostManagement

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

noncomputable def ordinary (key : Code Word) (group : Word)
    (main : Meta.Tags M) : Rates Q M := fun q a ↦
  let N := (tr.frame q).n
  let height := if a.row.isSome then Nat.clog 2 N else 2*Nat.clog 2 (N+1)
  Meta.capacity M q.val key.width (bits z) 22 height a.row.isSome group (Meta.tagAt tr main q a)

noncomputable def concurrent (n : ℕ) (key : Code Word) (group : Word)
    (main aux : Meta.Tags M) : Rates Q M := fun q a ↦
  let N := (tr.frame q).n
  let i := (tr.idx q).state.hist.rank
  if a.row.isSome then
    Meta.capacity M q.val key.width (bits z) (25+5*N) (N-1) true group (Meta.tagAt tr main q a) +
      (N-1+(Meta.outside tr n i).card)*Meta.ceiling tr n group aux
  else general tr n key group main aux q a

theorem ordinary_limit (le : n ≤ Q) (prior : q.val < n) (pub : tr.Posted q a)
    (seq : Meta.Sequential (tr.base n).state.hist) (key : Code Word) (group : Word)
    (main aux : Meta.Tags M) :
    Meta.due tr n key group main aux q a ≤ ordinary tr key group main q a := by
  cases row : a.row with
  | some x =>
    have bill := Meta.update_bill tr (key := key) group main aux le prior pub row
    simpa only [ordinary,row,Option.isSome_some,ite_true] using bill.ordinary seq
  | none =>
    rw [Meta.due,Meta.ordered_free tr le group aux (seq _ (Meta.audience tr le prior pub).1),Nat.add_zero]
    simpa only [ordinary,row,Option.isSome_none,Bool.false_eq_true,ite_false] using
      Meta.capacity_sequential tr pub (Meta.single tr le seq prior.le a) key group
        (Meta.tagAt tr main q a)

theorem concurrent_limit (le : n ≤ Q) (prior : q.val < n) (pub : tr.Posted q a)
    (key : Code Word) (group : Word) (main aux : Meta.Tags M) :
    Meta.due tr n key group main aux q a ≤ concurrent tr n key group main aux q a := by
  cases row : a.row with
  | some x =>
    have bill := Meta.update_bill tr (key := key) group main aux le prior pub row
    simpa only [concurrent,row,Option.isSome_some,ite_true] using bill.any
  | none =>
    simpa only [concurrent,row,Option.isSome_none,Bool.false_eq_true,ite_false] using
      due_all tr le prior pub key group main aux

variable (sites : Finset (Fin M)) (us : Fin M → List Word)

def scaled (multiplicity limit : Rates Q M) : Rates Q M :=
  fun q a ↦ (8000 + 8151 * multiplicity q a) * limit q a

structure PerPost (W : Wire P) (n : ℕ) (key : Code Word) (group : Word)
    (main aux : Meta.Tags M) (q : Fin Q) (a : Event (Fin M)) : Prop where
  cost : rate tr sites us W n key group main aux q a ≤
    scaled (most tr sites us W n key group main aux) (Meta.due tr n key group main aux) q a
  chain : Meta.Sequential (tr.base n).state.hist →
    rate tr sites us W n key group main aux q a ≤
      scaled (most tr sites us W n key group main aux) (ordinary tr key group main) q a
  any : rate tr sites us W n key group main aux q a ≤
    scaled (most tr sites us W n key group main aux) (concurrent tr n key group main aux) q a
  cross : let i := (tr.idx q).state.hist.rank
    Meta.outside tr n i ⊆ Meta.extraUsers (tr.base n).state.hist i
  extra : let i := (tr.idx q).state.hist.rank
    long tr n i ≤ special a * ((tr.base n).state.hist.dag.past i).card
  live : ∀ {x}, a.row = some x → Meta.UpdateBill tr n q a x key group main aux

theorem per_post (le : n ≤ Q) (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (group : Word) (main aux : Meta.Tags M) (prior : q.val < n) (pub : tr.Posted q a) :
    PerPost tr sites us W n key group main aux q a := by
  refine ⟨rate_bound tr sites us honest ok pub le_rfl,fun seq ↦ ?_,?_,
    Meta.outside_subset tr le _,?_,fun row ↦ Meta.update_bill tr group main aux le prior pub row⟩
  · exact rate_bound tr sites us honest ok pub (ordinary_limit tr le prior pub seq _ _ _ _)
  · exact rate_bound tr sites us honest ok pub (concurrent_limit tr le prior pub _ _ _ _)
  have bound := long_bound tr le (tr.idx q).state.hist.rank
  rwa [(Meta.audience tr le prior pub).2.1] at bound

end BeeKEMVariants.Dynamic.Delivery.Accounting
