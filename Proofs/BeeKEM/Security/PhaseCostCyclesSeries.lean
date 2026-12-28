module

public import Proofs.BeeKEM.Security.PhaseCostCyclesChain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Cycles.Series.Meter

open IdealSecret Wide Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Compile (Source Catalog Builders BuildTime)
open Cycles.Meter (Memory work run run_value run_within)

def entry (m q cut : Nat) : Source (Branch.menu m q cut) :=
  Source.byBits (fun _ _ ↦ ⟨true,1⟩) (fun i j ↦ ⟨Branch.rows cut i j,6⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem entry_cost (m q cut : Nat) :
    (entry m q cut).Within (Source.cache m q 6) :=
  Source.byBits_within _ _ _ _ (fun _ _ ↦ by exact (by decide : 1 ≤ 6)) (fun _ _ ↦ le_rfl)

variable (P : Nat → Suite) (n l r d : Nat → Nat)

def shortBudget (l r d : Nat → Nat) (z : Nat) :=
  (Cycles.Meter.queries (l z) (r z) (d z+1)).value

theorem shortBudget_eq : shortBudget l r d = queries l r d :=
  funext fun _ ↦ Cycles.Meter.queries_value _ _ _

def directory : Builders (list l r d) :=
  fun z _ ↦ entry (people l z) (queries l r d z) (l z+5)

def plain : Actor.Original P (positive n) (people l) (fun z ↦ Memory (l z)) :=
  fun z ↦ run (P z) (n z) (l z) (r z) (d z+1)

def derived : DerivedCode P (positive n) (people l) (queries l r d) (fun z ↦ Memory (l z)) :=
  fun z ↦ Actor.fixed (queries l r d z) (plain P n l r d z)

theorem plain_value :
    originals (queries l r d) (plain P n l r d) = family P n l r d :=
  funext fun z ↦ run_value (P z) (n z) (l z) (r z) (d z+1) _ (Nat.le_succ _)

theorem derived_value : Actor.tagged (derived P n l r d) = tagged P n l r d :=
  funext fun z ↦ funext fun _ ↦ congrFun (plain_value P n l r d) z

theorem plain_within : RawPrice (queries l r d) (fun z ↦ work (l z)) (plain P n l r d) :=
  fun z ↦ run_within (P z) (n z) (l z) (r z) (d z+1) _

theorem derived_within : FlexPrice (fun z ↦ work (l z)) (derived P n l r d) :=
  fun z ↦ Actor.fixed_fits (plain_within P n l r d z)

def price (l r d : Nat → Nat) (z : Nat) := Source.cache (people l z) (queries l r d z) 6

theorem directory_within : BuildTime (directory l r d) (price l r d) :=
  fun _ _ _ ↦ entry_cost _ _ _

theorem price_poly {l r d : Nat → Nat} (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (price l r d) :=
  Source.cache_poly (pl.add (PolyBound.const 1)) (queries_poly pl pr pd) (PolyBound.const 6)

abbrev rawKits := Auto.Meter.fixedRaw P (positive n) (directory l r d)
abbrev flexKits := Auto.Meter.fixedFlex P (positive n) (directory l r d)

theorem raw_eq : Auto.Meter.scheme (rawKits P n l r d) = raw P n l r d := rfl
theorem flex_eq : Auto.Meter.scheme (flexKits P n l r d) = flex P n l r d := rfl

theorem raw_fast {l r d : Nat → Nat} (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d) :
    Auto.Meter.Fast (rawKits P n l r d) :=
  Auto.Meter.stop_fast _ _ _ _ (price_poly pl pr pd) (directory_within l r d)

theorem flex_fast {l r d : Nat → Nat} (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d) :
    Auto.Meter.Fast (flexKits P n l r d) :=
  Auto.Meter.stop_fast _ _ _ _ (price_poly pl pr pd) (directory_within l r d)

end Proofs.BeeKEM.Security.Live.Phase.Cycles.Series.Meter
