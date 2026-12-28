module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedProgram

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

def sample (g : Variants.C1.History (Fin M)) (φ : Slots M) :
    Ledger.Decision (Fin M) → Input M
  | .publish e => .publish e (φ e.author g.rank)
  | .receive x i => .deliver x ((packets g (additional g x i)).map (CatchUp.moveItem (φ x)))
  | _ => .quiet

theorem sample_ok (g : Variants.C1.History (Fin M)) (φ : Slots M)
    (d : Ledger.Decision (Fin M)) : Supplied g φ (sample g φ d) d := by
  cases d with
  | receive x i => exact ⟨_,rfl,Supply.exists _ _ _ _⟩
  | _ => rfl

def referenceTape (φ : Slots M) (b : Fin Q) :=
  sample (tr.idx b).state.hist φ ((tr.idx b).plan (tr.cmd b))

theorem reference_fits (φ : Slots M) (n : Nat) : Fits tr φ (referenceTape tr φ) n :=
  fun _ _ ↦ sample_ok _ _ _

def identitySlots (M : Nat) : Slots M := fun _ ↦ id

def atPrefix (n : Nat) :=
  localAt tr (identitySlots M) (referenceTape tr (identitySlots M)) n

theorem canonical (n : Nat) (le : n ≤ Q) :
    Exact tr (atPrefix tr n) (identitySlots M) n :=
  exactAt tr n le (reference_fits tr _ _)

theorem concrete (n : Nat) (le : n ≤ Q) (x : Fin M) :
    let g := (tr.base n).state.hist
    let z := (atPrefix tr n).sites x
    z.snapshot.1 = Stage.listAt g (g.inbox x) ∧
      (∀ y, z.current y = Roster.address g (g.inbox x) y) ∧
      z.capacity = peak tr n x := by
  have ok := canonical tr n le
  refine ⟨?_,?_,ok.peak _⟩
  · simpa only [identitySlots,List.map_id] using (ok.snapshot tr x).1
  intro y
  simpa only [identitySlots,Option.map_id,id_eq] using ok.current tr x y

theorem charged_step (b : Fin Q) (src : Fits tr φ tape (b.val+1)) :
    let l := localAt tr φ tape b.val
    let out := execute l (creation tr b) (tip tr b.val) (tape b)
    out.1 = localAt tr φ tape (b.val+1) ∧
      expense l (creation tr b) (tip tr b.val) (tape b) ≤ price tr b := by
  have ok := exactAt tr b.val b.isLt.le (src.before tr b.val.le_succ)
  exact ⟨(local_step tr _ _ b).symm,(ok.execute tr (src b b.val.lt_succ_self)).2⟩

theorem inputs_append (st : Ledger.State (Fin M)) (x : Fin M)
    (rs tail : List (Request (Fin M))) :
    Hot.inputs st x (rs ++ tail) = Hot.inputs st x rs ++ Hot.inputs (Ledger.run st rs) x tail := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,Hot.inputs,Hot.inputs,List.cons_append,ih,Ledger.run_cons]

theorem tip_step (b : Fin Q) (x : Fin M) :
    tip tr (b.val+1) x = match tr.cmd b with
      | .inl _ => tip tr b.val x
      | .inr r => Hot.changeTop (tip tr b.val x) (Hot.input (tr.idx b).state r x) := by
  rw [tip,Home.requests_step,inputs_append,List.foldl_append,Home.ledger_eq tr _ b.isLt.le,
    ← tr.old]
  cases tr.cmd b <;> rfl

end BeeKEMVariants.Dynamic.Maintained
