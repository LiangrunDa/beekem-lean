module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialService

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

theorem Linear.dominated (line : Linear g) (known : i ∈ g.seen) (fresh : i ∉ g.inbox x) :
    g.inbox x ⊆ g.dag.past i := by
  intro j hj
  rcases lt_trichotomy j i with lt | eq | gt
  · exact line (g.sub x hj) known lt
  · exact (fresh (eq ▸ hj)).elim
  exact (fresh (g.localClosed x j hj (line known (g.sub x hj) gt))).elim

theorem flat (line : Linear (tr.idx q).state.hist) (r : Request (Fin M)) :
    Head.Trace.actual (tr.idx q).state r = 0 := by
  rw [Head.Trace.actual]
  cases h : Ledger.plan (tr.idx q).state r with
  | receive x j =>
    obtain ⟨_,_,known,fresh,_⟩ := Ledger.receive_origin h
    exact ite_eq_left (line.dominated known fresh)
  | _ => rfl

theorem snoc (s : Ledger.State (Fin M)) (l : List (Request (Fin M))) (r : Request (Fin M)) :
    Head.Trace.actuals s (l ++ [r]) =
      Head.Trace.actuals s l + Head.Trace.actual (Ledger.run s l) r := by
  induction l generalizing s with
  | nil => simp [Head.Trace.actuals, Ledger.run]
  | cons a l ih => simp only [List.cons_append,Head.Trace.actuals,ih,Ledger.run,List.foldl_cons,Nat.add_assoc]

theorem quiet (line : Chain tr n) (last : n ≤ Q) : Meta.overlaps tr n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let q : Fin Q := ⟨m,last⟩
    have h := before tr line (show q.val < m+1 from Nat.lt_succ_self m) last
    have prev := ih (back tr line (Nat.le_succ m) last) q.isLt.le
    rw [Meta.overlaps,Meta.requests,dite_eq_left (show m < Q from last)]
    change Head.Trace.actuals (Ledger.init tr.anchor)
      (Meta.requests tr q.val ++ match tr.cmd q with | .inl _ => [] | .inr v => [v]) = 0
    cases tr.cmd q with
    | inl _ =>
      dsimp only
      rw [List.append_nil]
      exact prev
    | inr r =>
      dsimp only
      rw [snoc,Meta.requests_run tr _ q.isLt.le,← tr.old,flat tr h r,Nat.add_zero]
      exact prev

theorem auxiliary (line : Chain tr n) (last : n ≤ Q) :
    Meta.allPapers tr n = [] ∧ ∀ y, Meta.papers tr n y = [] := by
  have le := (Meta.total_refs tr n).2.1
  rw [quiet tr line last] at le
  have eq : Meta.allPapers tr n = [] := List.length_eq_zero_iff.mp (by omega)
  refine ⟨eq,fun y ↦ List.flatMap_eq_nil_iff.mp eq y ?_⟩
  exact (Finset.mem_sort _).mpr (Finset.mem_univ _)

end Proofs.BeeKEM.Variants.C1.ChainMaterial
