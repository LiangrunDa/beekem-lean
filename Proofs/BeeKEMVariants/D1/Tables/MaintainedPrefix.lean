module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedStep

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

def cache (φ : Slots M) (tape : Fin Q → Input M) (n : Nat) :=
  ((List.finRange Q).take n).foldl (fun w b ↦ step w (tape b))
    (fun x ↦ blank M (φ x 0))

def peak (n : Nat) (x : Fin M) :=
  ((List.finRange Q).take n).foldl (fun k b ↦
    max k (people (tr.base (b.val+1)).state.hist x)) 0

def Fits (φ : Slots M) (tape : Fin Q → Input M) (n : Nat) :=
  ∀ b : Fin Q, b.val < n → Supplied (tr.idx b).state.hist φ (tape b)
    ((tr.idx b).plan (tr.cmd b))

def atCost (b : Fin Q) := upper (tr.idx b).state.hist ((tr.idx b).plan (tr.cmd b))

theorem one (b : Fin Q) (current : Correct w (tr.idx b).state.hist φ)
    (src : Supplied (tr.idx b).state.hist φ msg ((tr.idx b).plan (tr.cmd b))) :
    Advance w φ msg (tr.base (b.val+1)).state.hist (atCost tr b) := by
  rw [Home.state_step,atCost]
  cases cmd : tr.cmd b with
  | inl bit =>
    rw [cmd] at src
    change msg = .quiet at src
    rw [src]
    exact unchanged current
  | inr req =>
    rw [cmd] at src
    exact current.request (r := req) src

theorem cache_step (φ : Slots M) (tape : Fin Q → Input M) (b : Fin Q) :
    cache φ tape (b.val+1) = step (cache φ tape b.val) (tape b) := by
  simp only [cache,Home.segment,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem peak_step (b : Fin Q) (x : Fin M) :
    peak tr (b.val+1) x = max (peak tr b.val x) (people (tr.base (b.val+1)).state.hist x) := by
  simp only [peak,Home.segment,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem Fits.before (src : Fits tr φ tape n) {m : Nat} (le : m ≤ n) :
    Fits tr φ tape m := fun b lt ↦ src b (lt.trans_le le)

theorem maintained (n : Nat) (bound : n ≤ Q) (src : Fits tr φ tape n) :
    Correct (cache φ tape n) (tr.base n).state.hist φ ∧
      ∀ x, (cache φ tape n x).capacity = peak tr n x := by
  induction n with
  | zero =>
    rw [← Home.ledger_eq tr 0 bound]
    exact ⟨fun x ↦ start _ x _,fun _ ↦ rfl⟩
  | succ n ih =>
    let b : Fin Q := ⟨n,bound⟩
    obtain ⟨valid,cap⟩ := ih b.isLt.le (src.before tr n.le_succ)
    have current : Correct (cache φ tape b.val) (tr.idx b).state.hist φ := by
      rw [tr.old]
      exact valid
    have use := one tr b current (src b n.lt_succ_self)
    rw [show n+1 = b.val+1 from rfl,cache_step]
    exact ⟨use.good,fun x ↦ by rw [use.peak,peak_step,cap]⟩

theorem next (b : Fin Q) (src : Fits tr φ tape b.val)
    (send : Supplied (tr.idx b).state.hist φ msg ((tr.idx b).plan (tr.cmd b))) :
    Advance (cache φ tape b.val) φ msg (tr.base (b.val+1)).state.hist (atCost tr b) := by
  apply one tr b _ send
  rw [tr.old]
  exact (maintained tr b.val b.isLt.le src).1

theorem charged (n : Nat) (src : Fits tr φ tape n) (b : Fin Q) (lt : b.val < n) :
    charge (cache φ tape b.val) (tape b) ≤ atCost tr b :=
  (next tr b (src.before tr lt.le) (src b lt)).cost

end BeeKEMVariants.Dynamic.Maintained
