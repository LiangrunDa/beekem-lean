module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits some_value)

namespace RosterTest

variable {i : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k N : Nat}
    {b : User m} {s : View} {R : Tables m} {a : Fin 3}

open AncestorCheck (stage_steps stageFee stage_poly measureAge_steps ageFee age_poly)
open Lottery.Audit (reportBound report_poly readBound read_poly)

def fee (N q : Nat) :=
  reportBound N q + readBound N + 8 + ageFee N + stageFee N + 7

def bound (N q : Nat) := extractBound N + scanBound N (fee N q) + 2

theorem probe_steps (len : t.log.length ≤ N) (ok : Meter.Log.Fits R N)
    (k : Nat) (i : Slot q) (a : Fin 3) (p : User m × View) (mem : p ∈ R.leaks) :
    (probe k i t R a p).steps ≤ fee N q :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (initial_steps len i p.1)
    (measureAge_steps ok p.1 (ok.view p mem) (none : Option (Slot q))))
    (stage_steps ok _ _ _ _)) 7

theorem scan_steps (len : t.log.length ≤ N) (views : ViewBound t.log N)
    (k : Nat) (i : Slot q) (a : Fin 3) : (scan k i t a).steps ≤ bound N q := by
  have ok := fits len views
  simp only [scan,extract_value,bound]
  exact Nat.add_le_add_right (Nat.add_le_add (extract_steps len)
    (someOf_steps ok.leaks (probe_steps len ok k i a))) 2

theorem poly {N q : Nat → Nat} (pn : PolyBound N) (pq : PolyBound q) :
    PolyBound (fun z ↦ bound (N z) (q z)) :=
  let start := ((report_poly pn pq).add (read_poly pn)).add (PolyBound.const 8)
  let test := ((start.add (age_poly pn)).add (stage_poly pn)).add (PolyBound.const 7)
  ((extract_poly pn).add (scan_poly pn test)).add (PolyBound.const 2)

end RosterTest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
