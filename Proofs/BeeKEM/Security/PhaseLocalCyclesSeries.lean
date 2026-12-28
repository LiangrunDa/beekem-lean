module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesCurve
public import Proofs.BeeKEM.Security.PhaseLocalCyclesSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

namespace Binary

def succ (t : Nat → Nat) := fun z ↦ t z+1

def budget (m r d : Nat → Nat) := fun z ↦ cost (m z) (r z) (d z)

def height (m r d : Nat → Nat) := fun z ↦ Nat.clog 2 (budget m r d z + 2) + 1

theorem height_pos (m r d : Nat → Nat) : ∀ z, 0 < height m r d z := fun _ ↦ Nat.succ_pos _

def unit (n m r d : Nat → Nat) :=
  fun z ↦ allowance (m z+1) (n z) (budget m r d z + 1)

def original (P : Nat → Suite) (n m r d : Nat → Nat) : Raw P (succ n) (succ m) :=
  fun z ↦ actors (P z) (n z) (m z) (r z) (d z)

def derived (P : Nat → Suite) (n m r d : Nat → Nat) :
    Flex P (succ n) (succ m) (budget m r d) :=
  fun z _ ↦ ⟨original P n m r d z,1⟩

variable {P : Nat → Suite} {n m r d : Nat → Nat}

theorem raw_fits : RawFits (original P n m r d) (budget m r d) (unit n m r d) := by
  intro z
  exact within _ _ (Growing.All.distinct _) _ _ (by rw [Growing.All.size]; exact Nat.le_succ _)

theorem flex_fits :
    FlexFits (derived P n m r d) (cut (original P n m r d)) (unit n m r d) := by
  intro z tag
  refine ⟨?_,raw_fits (P := P) (n := n) (m := m) (r := r) (d := d) z,rfl⟩
  simp only [derived,unit,allowance]
  omega

theorem poly {a : Nat → Nat} (pa : PolyBound a) : PolyBound (succ a) :=
  pa.add (PolyBound.const 1)

theorem poly_budget (pm : PolyBound m) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (budget m r d) := by
  have upper := (((PolyBound.const 9).add ((PolyBound.const 3).mul pm)).add
    (pm.mul (poly pm))).add (pd.mul (pr.add (PolyBound.const 3)))
  obtain ⟨c,z,h⟩ := upper
  refine ⟨c,z,fun t lt ↦ le_trans ?_ (h t lt)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_self _ 2) _) _

theorem poly_height (pm : PolyBound m) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (height m r d) :=
  ((poly_budget pm pr pd).add (PolyBound.const 2)).clog_two.add (PolyBound.const 1)

theorem poly_unit (pn : PolyBound n) (pm : PolyBound m) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (unit n m r d) :=
  allowance_poly (poly pm) pn (poly (poly_budget pm pr pd))

end Binary

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
