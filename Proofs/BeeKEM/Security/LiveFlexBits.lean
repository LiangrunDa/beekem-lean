module

public import Proofs.BeeKEM.Security.LiveFlexPosition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.FlexBits

open MeasureTheory IdealSecret
open FlexEnd (level coord)

variable {U T : Type} {P : Suite} {n q h : Nat}

abbrev Cells (n q h : Nat) := Slot q → Fin h → Bits n
abbrev World (n q h : Nat) := Cells n q h × Position.Prefix (Bits n) (q+1)
abbrev Row (n h : Nat) := (Fin h → Bits n) × Bits n

noncomputable abbrev cells (n q h : Nat) : Measure (Cells n q h) :=
  Measure.pi fun _ : Slot q ↦ Measure.pi fun _ : Fin h ↦ uniform n

noncomputable abbrev worlds (n q h : Nat) : Measure (World n q h) :=
  (cells n q h).prod (Position.block (uniform n) (q+1))

noncomputable abbrev rowLaw (n h : Nat) : Measure (Row n h) :=
  (Measure.pi fun _ : Fin h ↦ uniform n).prod (uniform n)

def value (hh : 0 < h) (a : Cells n q h) (p : Public.Root U P) : Bits n :=
  a (Repeated.slot q p.op) (level hh p)

def toIndex (hh : 0 < h) (i : Slot q) (other : Public.Root U P → Bits n)
    (a : Cells n q h) (p : Public.Root U P) : Bits n :=
  if Repeated.slot q p.op ≤ i then value hh a p else other p

def replace (i : Slot q) (w : World n q h) (r : Row n h) : World n q h :=
  (Function.update w.1 i r.1, Function.update w.2 (coord i) r.2)

theorem replace_preserving (n h : Nat) (i : Slot q) :
    MeasurePreserving (fun x : World n q h × Row n h ↦ replace i x.1 x.2)
      ((worlds n q h).prod (rowLaw n h)) (worlds n q h) := by
  let row := Measure.pi fun _ : Fin h ↦ uniform n
  exact ((FiniteRefresh.preserving (fun _ : Slot q ↦ row) i).prod
    (FiniteRefresh.preserving (fun _ : ↥(Finset.range (q+1)) ↦ uniform n) (coord i))).comp
    (Batch.Pool.regroup (cells n q h) (Position.block (uniform n) (q+1)) row (uniform n))

variable (hh : 0 < h) (pad : Bits n) (test : T → Prop) (i : Slot q)
    (other : Public.Root U P → Bits n) (w : World n q h)

namespace At

def play (b : Bool) (s : Public.Program U P n T) (r : Row n h) : T :=
  let fresh := replace i w r
  (s.fill (toIndex hh i other fresh.1)).eval
    (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend fresh.2 pad))

def key (b : Bool) (p : Public.Root U P) (r : Row n h) : Bits n :=
  let fresh := replace i w r
  ReadTree.cut (FlexEnd.At.cut i b) (Position.extend fresh.2 pad) (p.op-1) 0
    (toIndex hh i other fresh.1 p)

theorem ask (b : Bool) (p : Public.Root U P) (j : Nat)
    (go : Bits n → Public.Program U P n T) (r : Row n h) :
    play hh pad i other w b (.ask p j go) r =
      play hh pad i other w b (go (key hh pad i other w b p r)) r := rfl

theorem reveal (b : Bool) (p : Public.Root U P)
    (go : Bits n → Public.Program U P n T) (r : Row n h) :
    play hh pad i other w b (.reveal p go) r =
      play hh pad i other w b (go (toIndex hh i other (replace i w r).1 p)) r := rfl

variable {p : Public.Root U P} {s : Public.Program U P n T} {free : Nat → Prop}

theorem other_row (r : Row n h) (le : p.op ≤ q+1) (ne : p.op-1 ≠ i.val) :
    toIndex hh i other (replace i w r).1 p = toIndex hh i other w.1 p := by
  have out : Repeated.slot q p.op ≠ i := by rwa [Ne, Fin.ext_iff, Repeated.slot_val le]
  simp only [toIndex, replace, value, Function.update_of_ne out]

theorem other_key (b : Bool) (r : Row n h) (le : p.op ≤ q+1) (ne : p.op-1 ≠ i.val) :
    key hh pad i other w b p r =
      ReadTree.cut i.val (Position.extend w.2 pad) (p.op-1) 0 (toIndex hh i other w.1 p) := by
  have mem : p.op-1 ∈ Finset.range (q+1) := Finset.mem_range.mpr (by omega)
  have out : (⟨p.op-1, mem⟩ : ↥(Finset.range (q+1))) ≠ coord i :=
    fun eq ↦ ne (congrArg Subtype.val eq)
  have cut : p.op-1 < FlexEnd.At.cut i b ↔ p.op-1 < i.val := by
    cases b <;> simp only [FlexEnd.At.cut, Bool.false_eq_true, ↓reduceIte]
    omega
  rw [key]
  dsimp only
  rw [other_row hh i other w r le ne]
  simp only [ReadTree.cut, cut, Position.extend,
    dite_eq_left mem, replace, Function.update_of_ne out]

theorem target (b : Bool) (r : Row n h) (le : p.op ≤ q+1) (hit : p.op-1 = i.val) :
    key hh pad i other w b p r = if b then r.1 (level hh p) else r.2 := by
  have eq : Repeated.slot q p.op = i := Fin.ext ((Repeated.slot_val le).trans hit)
  have mem : i.val ∈ Finset.range (q+1) := Finset.mem_range.mpr i.isLt
  cases b <;> simp [key, FlexEnd.At.cut, ReadTree.cut, hit, Position.extend,
    toIndex, value, replace, eq, coord, mem]

theorem spent (b : Bool) (r : Row n h) (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) (used : ¬ free i.val) :
    play hh pad i other w b s r = (s.fill (toIndex hh i other w.1)).eval
      (ReadTree.cut i.val (Position.extend w.2 pad)) := by
  induction s generalizing free with
  | stop => rfl
  | reveal p go ih =>
    rw [reveal, other_row hh i other w r limit.1 (fun eq ↦ used (eq ▸ once.1))]
    exact ih _ (once.2 _) (limit.2 _) (fun a ↦ used a.1)
  | ask p j go ih =>
    rw [ask, other_key hh pad i other w b r limit.1 (fun eq ↦ used (eq ▸ once.1))]
    exact ih _ (once.2 _) (limit.2 _) (fun a ↦ used a.1)

theorem hit_probability {j : Nat} {go : Bits n → Public.Program U P n T}
    (once : ((Public.Program.ask p j go).fill (fun _ ↦ pad)).Once free)
    (limit : (Public.Program.ask p j go).All (fun p ↦ p.op ≤ q+1))
    (hit : p.op-1 = i.val) (b : Bool) :
    rowLaw n h {r | test (play hh pad i other w b (.ask p j go) r)} =
      uniform n {z | test (((go z).fill (toIndex hh i other w.1)).eval
        (ReadTree.cut i.val (Position.extend w.2 pad)))} := by
  have fresh : MeasurePreserving (fun r : Row n h ↦ if b then r.1 (level hh p) else r.2)
      (rowLaw n h) (uniform n) := by
    cases b
    · exact measurePreserving_snd
    · exact (measurePreserving_eval (fun _ : Fin h ↦ uniform n) (level hh p)).comp
        measurePreserving_fst
  rw [← fresh.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg _
  ext r
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ask, target hh pad i other w b r limit.1 hit]
  exact iff_of_eq (congrArg test (spent hh pad i other w b r (once.2 _) (limit.2 _)
    (fun a ↦ a.2 hit.symm)))

theorem conditional (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    rowLaw n h {r | test (play hh pad i other w true s r)} =
      rowLaw n h {r | test (play hh pad i other w false s r)} := by
  induction s generalizing free with
  | stop => rfl
  | reveal p go ih =>
    by_cases hit : p.op-1 = i.val
    · apply congrArg _
      ext r
      have used : ¬ (free i.val ∧ i.val ≠ p.op-1) := fun a ↦ a.2 hit.symm
      simp only [Set.mem_ofPred_eq, reveal]
      rw [spent hh pad i other w true r (once.2 _) (limit.2 _) used,
        spent hh pad i other w false r (once.2 _) (limit.2 _) used]
    · simp only [reveal, other_row hh i other w _ limit.1 hit]
      exact ih _ (once.2 _) (limit.2 _)
  | ask p j go ih =>
    by_cases hit : p.op-1 = i.val
    · rw [hit_probability hh pad test i other w once limit hit true,
        hit_probability hh pad test i other w once limit hit false]
    · simp only [ask, other_key hh pad i other w _ _ limit.1 hit]
      exact ih _ (once.2 _) (limit.2 _)

end At

variable {s : Public.Program U P n T} {free : Nat → Prop}

theorem position_measure (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    worlds n q h {w | test ((s.fill (toIndex hh i other w.1)).eval
      (ReadTree.cut i.val (Position.extend w.2 pad)))} =
    worlds n q h {w | test ((s.fill (toIndex hh i other w.1)).eval
      (ReadTree.cut (i.val+1) (Position.extend w.2 pad)))} := by
  have move := replace_preserving n h i
  rw [← move.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    ← move.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    Measure.prod_apply (Set.to_countable _).measurableSet,
    Measure.prod_apply (Set.to_countable _).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ fun w ↦ At.conditional hh pad test i other w once limit)

theorem position (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    (worlds n q h).real {w | test ((s.fill (toIndex hh i other w.1)).eval
      (ReadTree.cut i.val (Position.extend w.2 pad)))} =
    (worlds n q h).real {w | test ((s.fill (toIndex hh i other w.1)).eval
      (ReadTree.cut (i.val+1) (Position.extend w.2 pad)))} :=
  congrArg ENNReal.toReal (position_measure hh pad test i other once limit)

end Proofs.BeeKEM.Security.Live.Wide.FlexBits
