module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedRead

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName

def tip (n : Nat) (x : Fin M) :=
  (Hot.inputs (Ledger.init tr.anchor) x (Home.requests tr n)).foldl Hot.changeTop none

theorem carry {st ft : Ledger.State (Fin M)} {v : Option (Name (Fin M))}
    (valid : Ledger.Valid st) (old : Hot.Top (address ft) st.hist (st.hist.inbox x) v)
    (rs : List (Request (Fin M))) (later : Ledger.Progress (Ledger.run st rs) ft) :
    let g := (Ledger.run st rs).hist
    Hot.Top (address ft) g (g.inbox x) ((Hot.inputs st x rs).foldl Hot.changeTop v) := by
  induction rs generalizing st v with
  | nil => exact old
  | cons r rs ih =>
    have ext := (Ledger.run_progress (Ledger.step st r) rs).trans later
    exact ih (Ledger.valid_step valid r) (old.step valid ext) later

theorem tip_ok (n : Nat) (le : n ≤ Q) (x : Fin M) :
    let st := (tr.base n).state
    Hot.Top (address st) st.hist (st.hist.inbox x) (tip tr n x) := by
  have eq := Home.ledger_eq tr n le
  rw [← eq]
  exact carry (Ledger.valid_init _) (Hot.top_empty _ _) _ (.refl _)

theorem tip_at (b : Fin Q) (x : Fin M) :
    let st := (tr.idx b).state
    Hot.Top (address st) st.hist (st.hist.inbox x) (tip tr b.val x) := by
  rw [tr.old]
  exact tip_ok tr _ b.isLt.le _

theorem source_eq (b : Fin Q) (x : Fin M) :
    let st := (tr.idx b).state
    let g := st.hist
    let db := (tr.idx b).book
    (tip tr b.val x = none ↔ Stage.sourceVersion db g x = none) ∧
    ∀ id, tip tr b.val x = some id ↔
      ∃ j, g.inbox x = g.dag.atEvent j ∧ address st j = id ∧
        Stage.sourceVersion db g x = some (db j) := by
  let st := (tr.idx b).state
  let db := (tr.idx b).book
  have someSource (j : Nat) (eq : st.hist.inbox x = st.hist.dag.atEvent j) :
      Stage.sourceVersion db st.hist x = some (db j) := by
    simp [Stage.sourceVersion,eq,st.hist.dag.cut_event]
  have top := tip_at tr b x
  constructor
  · constructor
    · intro off
      cases s : Stage.sourceVersion db st.hist x with
      | none => rfl
      | some v =>
        obtain ⟨j,_,eq,_⟩ := Stage.sourced s
        have h := (top _).mpr ⟨j,eq,rfl⟩
        simp [off] at h
    intro off
    cases h : tip tr b.val x with
    | none => rfl
    | some id =>
      obtain ⟨j,eq,_⟩ := (top _).mp h
      have clash := off.symm.trans (someSource j eq)
      contradiction
  intro id
  rw [top]
  exact ⟨fun ⟨j,eq,name⟩ ↦ ⟨j,eq,name,someSource j eq⟩,
    fun ⟨j,eq,name,_⟩ ↦ ⟨j,eq,name⟩⟩

end BeeKEMVariants.Dynamic.Maintained
