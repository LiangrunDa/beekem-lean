module

public import Proofs.BeeKEMVariants.D1.Stream.Steady

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} [LinearOrder U] (fee : Note U Sig → ℕ) (sign : Sign U Sig)
    (y : U) (s : Ledger.State U) (q : State U Sig)

open Boundary Threshold
variable {i : ℕ} {r : Request U} {rs : List (Request U)} {x : U} {c : ℕ}

def Stays (g : History U) (i : ℕ) (x : U) :=
  ∀ j ∈ g.seen, target (g.event j) = some x → i ∈ g.dag.past j

theorem Stays.clear {s : Ledger.State U} {y : U} {g : History U} (ext : s.hist.Extends g)
    (later : Stays g i x) (known : i ∈ s.hist.seen) (fresh : i ∉ s.hist.inbox y)
    (ready : s.hist.dag.past i ⊆ s.hist.inbox y)
    (who : (s.hist.event i).author = x) (issued : Trace.Issued s.hist) :
    Eligible s.hist (joined s.hist (s.hist.inbox y) i) (s.hist.event i).author := by
  let t := joined s.hist (s.hist.inbox y) i
  have sub : s.hist.dag.atEvent i ⊆ t := Finset.subset_union_right
  have inside : t ⊆ s.hist.seen := joined_sub (s.hist.sub y) known
  have empty : removals s.hist.event t x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hj
    have seen := inside mem
    have before := later j (ext.seen seen) ((congrArg target (ext.event j seen)).trans eq)
    rw [ext.past j seen] at before
    rcases Finset.mem_union.mp mem with old | here
    · exact fresh (s.hist.localClosed y j old before)
    rcases Finset.mem_insert.mp here with rfl | prev
    · exact s.hist.dag.not_past _ before
    exact fresh (s.hist.localClosed y j (ready prev) before)
  have old : Eligible s.hist (s.hist.dag.atEvent i) x := by
    refine eligible_iff.mpr ⟨who ▸ issued i known,?_⟩
    exact Finset.eq_empty_of_forall_notMem fun j mem ↦ by
      have got := removals_mono sub mem
      simp [empty] at got
  obtain ⟨⟨j,hj,eq⟩,_⟩ := eligible_adds.mp old
  rw [who]
  exact eligible_adds.mpr ⟨⟨j,sub hj,eq⟩,empty⟩

theorem stable_charge (ok : Trace.Tracked sign y s q c)
    (live : Stays (Ledger.run s (r :: rs)).hist i x)
    (row : ((Ledger.run s (r :: rs)).hist.event i).row = some x) :
    charge fee sign y i s q r = 0 := by
  unfold charge
  split
  · rename_i hit
    have same : (Trace.advance sign y s r q).files = q.files := by
      by_contra diff
      obtain ⟨j,recv,_⟩ := Trace.charged diff
      have eq : j = i := by simpa only [Trace.touch,recv,↓reduceIte,Option.some.injEq] using hit
      subst j
      obtain ⟨_,_,known,fresh,step,_⟩ := Ledger.receive_origin recv
      have ext := Ledger.run_extends s (r :: rs)
      rw [ext.event i known] at row
      have ready := row_ordinary recv row
      have eligible := Stays.clear ext live known fresh ready (Event.author_of_row row) ok.issued
      have clean : target (s.hist.event i) = none := by
        cases e : s.hist.event i <;> simp [e,Event.row,target] at row ⊢
      apply diff
      rw [Trace.advance,hit,step]
      exact no_files sign y q eligible fresh ready clean ok.valid.short
    rw [same,Nat.sub_self]
  exact rfl

theorem stable_bill (ok : Trace.Tracked sign y s q c)
    (live : Stays (Ledger.run s rs).hist i x)
    (row : ((Ledger.run s rs).hist.event i).row = some x) :
    bill fee sign y i s q rs = 0 := by
  induction rs generalizing s q c with
  | nil => rfl
  | cons r rs ih =>
    rw [bill,stable_charge fee sign y s q ok live row,Nat.zero_add]
    exact ih _ _ (ok.step r) live row

theorem stable_total [Fintype U] (anchor : U)
    (live : Stays (Ledger.run (Ledger.init anchor) rs).hist i x)
    (row : ((Ledger.run (Ledger.init anchor) rs).hist.event i).row = some x) :
    total fee sign anchor i rs = 0 :=
  Finset.sum_eq_zero (fun u _ ↦ stable_bill fee sign u _ _ (Trace.start ..) live row)

end Proofs.BeeKEM.Variants.C1.Head.Fan
