module

public import Proofs.BeeKEM.Security.WideScore
public import Proofs.BeeKEM.Security.LiveWaveBounds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.FlexEnd

open MeasureTheory IdealSecret

variable {U T : Type} {P : Suite} {n q h : Nat}

abbrev Cells (P : Suite) (q h : Nat) := Slot q → Fin h → P.DK

def level (hh : 0 < h) (p : Public.Root U P) : Fin h :=
  if lt : p.tree.depth < h then ⟨p.tree.depth, lt⟩ else ⟨0, hh⟩

theorem level_eq (hh : 0 < h) (p : Public.Root U P) (lt : p.tree.depth < h) :
    (level hh p).val = p.tree.depth := by rw [level, dite_eq_left lt]

def value (hh : 0 < h) (enc : P.DK → Bits n) (a : Cells P q h) (p : Public.Root U P) :
    Bits n := enc (a (Repeated.slot q p.op) (level hh p))

noncomputable abbrev cells [MeasurableSpace P.DK] (S : Measure P.DK) (q h : Nat) :=
  Measure.pi fun _ : Slot q ↦ Measure.pi fun _ : Fin h ↦ S

abbrev World (P : Suite) (n q h : Nat) :=
  Cells P q h × Position.Prefix (Bits n) (q+1)

abbrev Row (P : Suite) (n h : Nat) := (Fin h → P.DK) × Bits n

def coord (i : Slot q) : ↥(Finset.range (q+1)) := ⟨i.val, Finset.mem_range.mpr i.isLt⟩

def replace (i : Slot q) (w : World P n q h) (r : Row P n h) : World P n q h :=
  (Function.update w.1 i r.1, Function.update w.2 (coord i) r.2)

variable (hh : 0 < h) (pad : Bits n) (enc : P.DK → Bits n)

def run (b : Bool) (s : Public.Program U P n T) (w : World P n q h) : T :=
  (s.fill (value hh enc w.1)).eval
    (ReadTree.cut (if b then 0 else q+1) (Position.extend w.2 pad))

theorem run_reveal (b : Bool) (p : Public.Root U P) (go : Bits n → Public.Program U P n T)
    (w : World P n q h) :
    run hh pad enc b (.reveal p go) w =
      run hh pad enc b (go (value hh enc w.1 p)) w := rfl

theorem run_ask (b : Bool) (p : Public.Root U P) (j : Nat)
    (go : Bits n → Public.Program U P n T) (w : World P n q h) (le : p.op ≤ q+1) :
    run hh pad enc b (.ask p j go) w = run hh pad enc b
      (go (if b then value hh enc w.1 p else w.2 (coord (Repeated.slot q p.op)))) w := by
  have lt : p.op - 1 ∈ Finset.range (q+1) := Finset.mem_range.mpr (by omega)
  have eq : coord (Repeated.slot q p.op) = ⟨p.op - 1, lt⟩ :=
    Subtype.ext (Repeated.slot_val le)
  cases b <;> simp [run, Public.Program.fill, ReadTree.eval, ReadTree.cut,
    Position.extend, eq, lt, Finset.mem_range.mp lt]

theorem off (w : World P n q h) (i : Slot q) (r : Row P n h) (p : Public.Root U P)
    (le : p.op ≤ q+1) (ne : p.op - 1 ≠ i.val) :
    value hh enc (replace i w r).1 p = value hh enc w.1 p ∧
      (replace i w r).2 (coord (Repeated.slot q p.op)) =
        w.2 (coord (Repeated.slot q p.op)) := by
  have diff : Repeated.slot q p.op ≠ i := by rwa [Ne, Fin.ext_iff, Repeated.slot_val le]
  have coord_ne : coord (Repeated.slot q p.op) ≠ coord i :=
    fun he ↦ diff (Fin.ext (congrArg Subtype.val he))
  simp only [value, replace, Function.update_of_ne diff, Function.update_of_ne coord_ne, and_self]

theorem run_off (b : Bool) (w : World P n q h) (i : Slot q) (r : Row P n h)
    {s : Public.Program U P n T} {free : Nat → Prop}
    (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) (used : ¬free i.val) :
    run hh pad enc b s (replace i w r) = run hh pad enc b s w := by
  induction s generalizing free with
  | stop => rfl
  | reveal p go ih =>
    have eq := off hh enc w i r p limit.1 (fun e ↦ used (e ▸ once.1))
    rw [run_reveal, run_reveal, eq.1]
    exact ih _ (once.2 _) (limit.2 _) (fun h ↦ used h.1)
  | ask p j go ih =>
    have eq := off hh enc w i r p limit.1 (fun e ↦ used (e ▸ once.1))
    rw [run_ask hh pad enc b p j go _ limit.1, run_ask hh pad enc b p j go w limit.1,
      eq.1, eq.2]
    exact ih _ (once.2 _) (limit.2 _) (fun h ↦ used h.1)

end Proofs.BeeKEM.Security.Live.Wide.FlexEnd
