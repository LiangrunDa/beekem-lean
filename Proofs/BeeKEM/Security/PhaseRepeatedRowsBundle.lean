module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsCovered
public import Proofs.BeeKEM.Security.PhaseRepeatedRowsCost
public import Proofs.BeeKEM.Security.CommonPackCostRules
public import Proofs.BeeKEM.Security.PhaseCostCyclesSeries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {P : Nat → Suite} {n m q l r d h : Nat → Nat}

open MeasureTheory Batch.Path
open scoped ENNReal

open Common.Pack.Meter (Bundle Routines Timed Ready Fast)
open Cycles.Series (people queries levels depth queries_poly levels_poly)

def bundle (m q l : Nat → Nat) : Bundle (protocol m q l) :=
  Bundle.earlier (fun _ ↦ Nat.succ_pos 0) (timed m q l)

theorem cheap (pq : PolyBound q) : (bundle m q l).Cheap :=
  Bundle.earlier_cheap _ _ pq (timed_fast pq)

abbrev code (l r d : Nat → Nat) : Bundle (fixed l r d) :=
  bundle (people l) (queries l r d) l

variable (pn : PolyBound n) (pl : PolyBound l) (pr : PolyBound r) (pd : PolyBound d)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (positive n z))
    (e : ∀ z, (P z).SK ↪ Bits (positive n z)) (enc : ∀ z, (P z).DK → Bits (positive n z))

include pl pr pd

theorem code_cheap : (code l r d).Cheap := cheap (queries_poly pl pr pd)

theorem ready : Ready (code l r d).engine :=
  Bundle.ready _ (pl.add (PolyBound.const 1)) (queries_poly pl pr pd)
    (PolyBound.const 1) (code_cheap pl pr pd)

include pn

theorem raw_fast :
    Fast ((code l r d).raw (depth l r d) fill pad e (Series.Meter.plain P n l r d)) :=
  Bundle.raw_fast _ _ _ _ _ _ (pn.add (PolyBound.const 1)) (pl.add (PolyBound.const 1))
    (queries_poly pl pr pd) (levels_poly pl pr pd) (code_cheap pl pr pd)
    (Cycles.Meter.work_poly pl) (Series.Meter.plain_within P n l r d)

theorem flex_fast :
    Fast ((code l r d).flex (depth l r d) fill pad e (Series.Meter.derived P n l r d) enc) :=
  Bundle.flex_fast _ _ _ _ _ _ _ (pn.add (PolyBound.const 1)) (pl.add (PolyBound.const 1))
    (queries_poly pl pr pd) (levels_poly pl pr pd) (code_cheap pl pr pd)
    (Cycles.Meter.work_poly pl) (Series.Meter.derived_within P n l r d)

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
