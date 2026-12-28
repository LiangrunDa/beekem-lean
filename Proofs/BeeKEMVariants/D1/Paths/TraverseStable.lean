module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseBirthHeader

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Traverse.Address
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage D1Path D1Reset.OnTrace

variable {P S W A : Type} {M Q n i j : ℕ} {q : Fin Q}
  {a : Variants.C1.Event (Fin M)} (tr : Trace Q M P S W A)

theorem retain_step (x : Fin M) (pub : (tr.idx q).event (tr.cmd q) = some a)
    (mem : i ∈ (tr.idx q).state.hist.seen) :
    history tr x (q.val+1) i = history tr x q.val i := by
  rw [history,dite_eq_left q.isLt]
  rw [pub,D1Reset.next,Function.update_of_ne ((tr.idx q).state.hist.before mem).ne]

theorem retained (x : Fin M) (n : ℕ) (le : n ≤ Q)
    (mem : i ∈ (tr.base n).state.hist.seen) (born : lookup tr.flags i = some q) :
    (history tr x n i).header = birthHeader tr x q := by
  induction n with
  | zero =>
    rw [Trace.base,tr.start] at mem
    exact False.elim (Finset.notMem_empty i mem)
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    rw [show n+1 = b.val+1 from rfl,tr.ending,Trace.after] at mem
    cases pub : (tr.idx b).event (tr.cmd b) with
    | none =>
      rw [(Stage.Index.pass b pub).1,tr.old] at mem
      rw [show n+1 = b.val+1 from rfl,history,dite_eq_left b.isLt]
      rw [pub,D1Reset.next]
      exact ih b.isLt.le mem
    | some a =>
      rw [(Stage.Index.send b pub).1] at mem
      rcases Finset.mem_insert.mp mem with eq | prev
      · have issued := tr.birth pub
        rw [eq] at born
        have same := Option.some.inj (born.symm.trans issued)
        rw [eq,same]
        rfl
      rw [show n+1 = b.val+1 from rfl,retain_step tr x pub prev]
      rw [tr.old] at prev
      exact ih b.isLt.le prev

theorem single (old : (args tr q a).source = some j) : ¬ D1Wire.forked tr q a := by
  have given : (args tr q a).good (tr.idx q).state.hist a (cached tr q) :=
    D1Reset.reference_good ..
  rw [D1Reset.Input.good,old] at given
  intro fork
  have none := (D1Reset.no_source (tr.idx q).book (tr.idx q).state.hist a.author).mpr (.inr fork)
  simp [sourceVersion,given.2,(tr.idx q).state.hist.dag.cut_event] at none

end BeeKEMVariants.Dynamic.D1Traverse.Address
