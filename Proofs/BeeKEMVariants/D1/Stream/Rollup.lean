module

public import Proofs.BeeKEMVariants.D1.Stream.Sequential

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

open IdealSecret
variable {Q M i n z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)

variable (f g : Fin Q → Variants.C1.Event (Fin M) → ℕ)

theorem next_sum (q : Fin Q) :
    accumulate tr (q.val+1) f = accumulate tr q.val f +
      ((tr.idx q).event (tr.cmd q)).elim 0 (f q) := by
  have h : q.val < (List.finRange Q).length := by simp
  simp [accumulate,List.take_succ_eq_append_getElem h]

theorem sum_both (le : n ≤ Q) :
    accumulate tr n (fun q a ↦ f q a + g q a) = accumulate tr n f + accumulate tr n g := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    have prev : accumulate tr q.val (fun q a ↦ f q a + g q a) =
        accumulate tr q.val f + accumulate tr q.val g := ih (Nat.le_of_succ_le le)
    rw [next_sum tr (fun q a ↦ f q a + g q a) q,next_sum tr f q,next_sum tr g q,prev]
    cases (tr.idx q).event (tr.cmd q) <;> simp only [Option.elim] <;> omega

theorem by_rank (le : n ≤ Q) (v : ℕ → ℕ) :
    ∑ i ∈ (tr.base n).state.hist.seen, v i =
      accumulate tr n (fun q _ ↦ v (tr.idx q).state.hist.rank) := by
  induction n with
  | zero =>
    rw [Trace.base,tr.start]
    change ∑ i ∈ (∅ : Finset ℕ), v i = 0
    exact Finset.sum_empty
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    rw [next_sum tr _ q,← ih (Nat.le_of_succ_le le),← tr.old q,tr.ending q,Trace.after]
    cases pub : (tr.idx q).event (tr.cmd q) with
    | none => rw [(Stage.Index.pass q pub).1]; rfl
    | some a =>
      rw [(Stage.Index.send q pub).1,History.publish_seen,Finset.sum_insert (History.fresh _)]
      exact Nat.add_comm ..

theorem sum_incident (le : n ≤ Q) (group : Word) (tags : Tags M) :
    billed (tr.base n).state tr.anchor group tags (allPapers tr n) =
      accumulate tr n fun q _ ↦ incident tr n group tags (tr.idx q).state.hist.rank := by
  rw [invoice tr le,by_rank tr le]

end BeeKEMVariants.Dynamic.D1Wire.Meta
end
