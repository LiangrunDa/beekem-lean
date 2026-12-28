module

public import Proofs.BeeKEMVariants.D1.Machine.PortBound
public import Proofs.BeeKEMVariants.D1.Protocol.LogicPort

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

open BeeKEMVariants.Dynamic
open Security.IdealSecret (Bits)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

section Prefix

variable {T S W : Type} (tr : Stage.Trace Q (M+1) T S W A)

theorem sized_base (j : Nat) (le : j ≤ Q) :
    Sized Q (tr.base j).state ∧ (tr.base j).state.log.length ≤ j := by
  induction j with
  | zero =>
    rw [Stage.Trace.base, tr.start]
    exact ⟨sized_start Q tr.anchor, le_rfl⟩
  | succ j ih =>
    let q : Fin Q := ⟨j,le⟩
    have before : Sized Q (tr.idx q).state ∧ (tr.idx q).state.log.length ≤ j := by
      rw [tr.old]
      exact ih (by omega)
    rw [show j+1 = q.val+1 by rfl, tr.ending]
    simp only [Stage.Trace.after, Stage.Index.next]
    cases tr.cmd q with
    | inl _ => exact ⟨before.1, before.2.trans (Nat.le_succ j)⟩
    | inr r =>
      refine ⟨before.1.after (before.2.trans q.isLt.le) r, ?_⟩
      rw [Ledger.log_length]
      exact Nat.succ_le_succ before.2

theorem sized_idx (q : Fin Q) :
    Sized Q (tr.idx q).state ∧ (tr.idx q).state.hist.rank < Q+2 := by
  rw [tr.old]
  have h := sized_base tr q.val q.isLt.le
  exact ⟨h.1,h.1.room (h.2.trans q.isLt.le)⟩

theorem sized_prefix (i : Nat) (le : i ≤ Q*(M+1+1)) :
    Sized Q (tr.run i).value.app.data.idx.state ∧
      (tr.run i).value.app.data.idx.state.log.length ≤ Q := by
  rcases le.eq_or_lt with same | lt
  · rw [same]
    exact sized_base tr Q le_rfl
  obtain ⟨⟨q, o⟩, he⟩ := finProdFinEquiv.surjective (⟨i,lt⟩ : Fin (Q*(M+1+1)))
  have atSlot : i = q.val*(M+1+1) + o.val :=
    (congrArg Fin.val he).symm.trans (Birth.slot_val q o)
  rw [atSlot, (tr.track q o.val (Nat.le_of_lt_succ o.isLt)).1]
  have h := sized_base tr q.val q.isLt.le
  exact ⟨h.1, h.2.trans q.isLt.le⟩

theorem prefix_length (i : Nat) (le : i ≤ Q*(M+1+1)) :
    (encode Q (tr.run i).value.app.data.idx.state).length ≤ stateBound M Q :=
  (sized_prefix tr i le).1.bound

end Prefix

def patchBound (Q t : Nat) := listBudget (Q+2) (D1Port.listCap t)

@[fun_prop] theorem patchBound_time {q t : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x ↦ patchBound (q x) (t x)) enc encUnary := by
  unfold patchBound listBudget D1Port.listCap D1Port.atomCap
  fun_prop

variable {P : Nat → Suite} {bits : Nat → Nat} {z t : Nat}
  {S : Setup P bits} {W : PPT.Wire P}

theorem patch_length {tr : D1Port.World P bits z Q M A}
    (budget : D1Port.Budget S W z t tr) (i : Nat) (le : i ≤ Q*(M+1)) :
    (patches W z (tr.run i).value.app.data).length ≤ patchBound Q t :=
  tabBudget_le fun j _ ↦ budget.message_length i le j

def controlBound (m q t : Nat) :=
  pairBudget (stateBound m q) (pairBudget (patchBound q t) (D1Port.listCap t))

@[fun_prop] theorem controlBound_time {m q t : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x ↦ controlBound (m x) (q x) (t x)) enc encUnary := by
  unfold controlBound pairBudget D1Port.listCap D1Port.atomCap
  fun_prop

theorem control_length {tr : D1Port.World P bits z Q (M+1) A}
    (budget : D1Port.Budget S W z t tr) (i : Nat) (le : i ≤ Q*(M+1+1)) :
    let x := (tr.run i).value.app
    (pair (encode Q x.data.idx.state)
      (pair (patches W z x.data) (D1Port.patchCode W z x.batch))).length ≤ controlBound M Q t :=
  pairBudget_le (prefix_length tr i le)
    (pairBudget_le (patch_length budget i le) (budget.batch_length i le))

end Proofs.BeeKEM.Variants.C1.D1Logic
