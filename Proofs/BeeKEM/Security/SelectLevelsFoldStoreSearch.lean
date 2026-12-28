module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreProbe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits testAll testAll_steps testBound testAll_value test_poly
  rotated rotated_value rotated_steps)
open Lottery.Audit (issued issued_steps issued_value issueBound)
open Wide.Select.Meter (first_steps first_value)

def probeFee (m q N : Nat) := extractBound N +
  testBound (m+1) (scanBound N 24 + testBound (q+1) (debtFee N+10) + 4) + 2

theorem probe_steps (B : Table m q) (k : Nat) (i : Slot q) (len : t.log.length ≤ N)
    (views : ViewBound t.log N) : (probe B k i t).steps ≤ probeFee m q N := by
  have fit : Wide.Select.Meter.Log.Fits (extract t.log).value N := by
    rw [extract_value]
    exact fits len views
  refine Nat.add_le_add_right (Nat.add_le_add (extract_steps len) (testAll_steps ?_)) _
  intro x
  refine Nat.add_le_add_right (Nat.add_le_add (Cost.scan_mono len le_rfl) (testAll_steps ?_)) _
  exact fun j ↦ Nat.add_le_add_right (debt_steps fit k i x j) 10

theorem probe_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ probeFee (m z) (q z) (N z)) :=
  let row := test_poly (pq.add (PolyBound.const 1)) ((debt_poly pn).add (PolyBound.const 10))
  let col := ((scan_poly pn (PolyBound.const 24)).add row).add (PolyBound.const 4)
  ((extract_poly pn).add (test_poly (pm.add (PolyBound.const 1)) col)).add (PolyBound.const 2)

variable (B : Fin R → Table m q) (k : Nat) (i : Slot q) (t : Transcript (User m))

def search : Tick (Option (Fin R)) :=
  let r := Wide.Select.Meter.first (fun a ↦ probe (B a) k i t) (List.finRange R)
  ⟨r.value,r.steps + 4*R + 2⟩

theorem search_value : (search B k i t).value =
    (List.finRange R).find? (fun a ↦ (probe (B a) k i t).value) :=
  first_value _ _

theorem exists_iff : (search B k i t).value.isSome = true ↔ ∃ a, Matches (B a) k i t := by
  simp only [search_value,List.find?_isSome,List.mem_finRange,true_and,probe_iff]

theorem found {a : Fin R} (yes : (search B k i t).value = some a) : Matches (B a) k i t := by
  rw [search_value] at yes
  have saved := List.find?_some yes
  exact (probe_iff _ _ _ _).mp saved

def searchFee (m q R : Nat) := scanBound R (probeFee m q (q+1)) + 4*R + 2

theorem search_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (search B k i t).steps ≤ searchFee m q R :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (first_steps List.length_finRange.le (fun a _ ↦ probe_steps (B a) k i len views)) _) _

theorem search_poly {m q R : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound R) :
    PolyBound (fun z ↦ searchFee (m z) (q z) (R z)) :=
  let fee := probe_poly pm pq (pq.add (PolyBound.const 1))
  ((scan_poly pr fee).add ((PolyBound.const 4).mul pr)).add (PolyBound.const 2)

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
