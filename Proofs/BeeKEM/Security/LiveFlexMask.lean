module

public import Proofs.BeeKEM.Security.LiveFlexBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.FlexMask

open MeasureTheory IdealSecret
open FlexBits (value replace replace_preserving)

variable {U T : Type} {P : Suite} {n q h : Nat}

def toIndex (hh : 0 < h) (_i : Slot q) (useRow : Slot q → Bool)
    (other : Public.Root U P → Bits n) (a : FlexBits.Cells n q h) (p : Public.Root U P) : Bits n :=
  if useRow (Repeated.slot q p.op) then value hh a p else other p

variable (i : Slot q) (fixed : Public.Root U P → Bits n)

def freeze : Public.Program U P n T → Public.Program U P n T
  | .stop t => .stop t
  | .reveal p go => .reveal p fun z ↦ freeze (go (if p.op-1 < i.val then fixed p else z))
  | .ask p j go => .ask p j fun z ↦ freeze (go z)

variable {s : Public.Program U P n T} {free : Nat → Prop} (pad : Bits n)

theorem freeze_once (once : (s.fill (fun _ ↦ pad)).Once free) :
    ((freeze i fixed s).fill (fun _ ↦ pad)).Once free := by
  induction s generalizing free with
  | stop => trivial
  | reveal p go ih => exact ⟨once.1, fun _ ↦ ih _ (once.2 _)⟩
  | ask p j go ih => exact ⟨once.1, fun _ ↦ ih _ (once.2 _)⟩

theorem freeze_all (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    (freeze i fixed s).All (fun p ↦ p.op ≤ q+1) := by
  induction s with
  | stop => trivial
  | reveal p go ih => exact ⟨limit.1, fun _ ↦ ih _ (limit.2 _)⟩
  | ask p j go ih => exact ⟨limit.1, fun _ ↦ ih _ (limit.2 _)⟩

variable (hh : 0 < h) (useRow : Slot q → Bool) (other : Public.Root U P → Bits n)
    (w : FlexBits.World n q h) (r : FlexBits.Row n h) {p : Public.Root U P}

theorem before (le : p.op ≤ q+1) (lt : p.op-1 < i.val) :
    toIndex hh i useRow other (replace i w r).1 p = toIndex hh i useRow other w.1 p := by
  have out : Repeated.slot q p.op ≠ i := by
    rw [Ne, Fin.ext_iff, Repeated.slot_val le]
    exact lt.ne
  simp only [toIndex, replace, value, Function.update_of_ne out]

theorem later (active : useRow i = true) (le : p.op ≤ q+1) (ge : i.val ≤ p.op-1) :
    toIndex hh i useRow other (replace i w r).1 p =
      FlexBits.toIndex hh i (toIndex hh i useRow other w.1) (replace i w r).1 p := by
  rcases ge.eq_or_lt with hit | lt
  · have eq : Repeated.slot q p.op = i := Fin.ext ((Repeated.slot_val le).trans hit.symm)
    simp [toIndex, FlexBits.toIndex, eq, active]
  · have gt : i < Repeated.slot q p.op := by
      rw [Fin.lt_def, Repeated.slot_val le]
      exact lt
    simp [toIndex, FlexBits.toIndex, value, replace, gt.not_ge, Function.update_of_ne gt.ne']

theorem freeze_eval (active : useRow i = true) (b : Bool)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    (s.fill (toIndex hh i useRow other (replace i w r).1)).eval
        (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend (replace i w r).2 pad)) =
      FlexBits.At.play hh pad i (toIndex hh i useRow other w.1) w b
        (freeze i (toIndex hh i useRow other w.1) s) r := by
  induction s with
  | stop => rfl
  | reveal p go ih =>
    rw [freeze, FlexBits.At.reveal, Public.Program.fill, ReadTree.eval]
    by_cases lt : p.op-1 < i.val
    · rw [ite_eq_left lt, before i hh useRow other w r limit.1 lt]
      exact ih _ (limit.2 _)
    · rw [ite_eq_right lt, later i hh useRow other w r active limit.1 (not_lt.mp lt)]
      exact ih _ (limit.2 _)
  | ask p j go ih =>
    rw [freeze, FlexBits.At.ask, Public.Program.fill, ReadTree.eval]
    have eq :
        ReadTree.cut (FlexEnd.At.cut i b) (Position.extend (replace i w r).2 pad) (p.op-1) j
          (toIndex hh i useRow other (replace i w r).1 p) =
        FlexBits.At.key hh pad i (toIndex hh i useRow other w.1) w b p r := by
      by_cases lt : p.op-1 < i.val
      · have lt' : p.op-1 < FlexEnd.At.cut i b := by
          cases b
          · exact Nat.lt_succ_of_lt lt
          · exact lt
        simp only [FlexBits.At.key, ReadTree.cut, ite_eq_left lt']
      · rw [later i hh useRow other w r active limit.1 (not_lt.mp lt)]
        rfl
    rw [eq]
    exact ih _ (limit.2 _)

variable {hh pad i useRow other w}

theorem conditional (hh : 0 < h) (pad : Bits n) (test : T → Prop) (i : Slot q)
    (useRow : Slot q → Bool) (other : Public.Root U P → Bits n)
    (w : FlexBits.World n q h) (active : useRow i = true)
    (once : (s.fill (fun _ ↦ pad)).Once free) (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    FlexBits.rowLaw n h {r | test ((s.fill (toIndex hh i useRow other (replace i w r).1)).eval
      (ReadTree.cut i.val (Position.extend (replace i w r).2 pad)))} =
    FlexBits.rowLaw n h {r | test ((s.fill (toIndex hh i useRow other (replace i w r).1)).eval
      (ReadTree.cut (i.val+1) (Position.extend (replace i w r).2 pad)))} := by
  let a := freeze i (toIndex hh i useRow other w.1) s
  have eq := FlexBits.At.conditional hh pad test i (toIndex hh i useRow other w.1) w
    (s := a) (freeze_once _ _ pad once) (freeze_all _ _ limit)
  simp only [a, ← freeze_eval i pad hh useRow other w _ active _ limit] at eq
  exact eq

theorem position_measure (hh : 0 < h) (pad : Bits n) (test : T → Prop) (i : Slot q)
    (useRow : Slot q → Bool) (other : Public.Root U P → Bits n) (active : useRow i = true)
    (once : (s.fill (fun _ ↦ pad)).Once free) (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    FlexBits.worlds n q h {w | test ((s.fill (toIndex hh i useRow other w.1)).eval
      (ReadTree.cut i.val (Position.extend w.2 pad)))} =
    FlexBits.worlds n q h {w | test ((s.fill (toIndex hh i useRow other w.1)).eval
      (ReadTree.cut (i.val+1) (Position.extend w.2 pad)))} := by
  have move := replace_preserving n h i
  rw [← move.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    ← move.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    Measure.prod_apply (Set.to_countable _).measurableSet,
    Measure.prod_apply (Set.to_countable _).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ fun w ↦ conditional hh pad test i useRow other w
    active once limit)

theorem position (hh : 0 < h) (pad : Bits n) (test : T → Prop) (i : Slot q)
    (useRow : Slot q → Bool) (other : Public.Root U P → Bits n) (active : useRow i = true)
    (once : (s.fill (fun _ ↦ pad)).Once free) (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    (FlexBits.worlds n q h).real {w | test ((s.fill (toIndex hh i useRow other w.1)).eval
      (ReadTree.cut i.val (Position.extend w.2 pad)))} =
    (FlexBits.worlds n q h).real {w | test ((s.fill (toIndex hh i useRow other w.1)).eval
      (ReadTree.cut (i.val+1) (Position.extend w.2 pad)))} :=
  congrArg ENNReal.toReal (position_measure hh pad test i useRow other active once limit)

end Proofs.BeeKEM.Security.Live.Wide.FlexMask
