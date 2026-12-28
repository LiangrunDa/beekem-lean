module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestRead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

open Storage.Many (Follows)
open OperationTrace (Same)
open Adaptive (Policy)

namespace Native

open Finset
open TracePlan (chosen required mem_chosen)
open Exposure (revealed)
open Neighborhood (Coord)
open Cuts

namespace Pricing

abbrev Board (m q : Nat) := Slot q → Cuts.Rule m q

def All (F : Board m q) (hh : 0 < h) (k : Nat) (t : Transcript (User m)) :=
  ∀ i : Slot q, Screen.Marked i.val t → present h i t → Pass (F i) hh k i t

theorem All.moves {F : Board m q} (sim : Follows t r) (yes : All F hh k t) : All F hh k r := by
  have x : Same t r := ⟨sim.dag.symm,Phase.events sim.edits⟩
  intro i mark ok
  rw [present,← x.least hh] at ok
  exact Pricing.moves sim (yes i (sim.asked _ mark) ok)

variable (F : Board m q) (hh : 0 < h) (k : Nat) (t : Transcript (User m))

def check : Tick Bool := Cost.every (List.finRange (q+1)) fun i ↦ checkOne (F i) hh k i t

theorem checked : (check F hh k t).value = true ↔ All F hh k t := by
  simp only [check,Cost.every_true,List.mem_finRange,forall_const,one,All]

def fee (m q h : Nat) :=
  scanBound (q+1) (scanBound (q+1) 16 + BoundedProfile.fee m q h +
    (forbidFee q + gateFee m q h) + (m+q+12))

theorem check_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (check F hh k t).steps ≤ fee m q h :=
  Cost.every_steps List.length_finRange.le fun i _ ↦ Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Cost.scan_mono len le_rfl)
      (BoundedProfile.least_steps h i len views)) (test_steps (F i) hh k i t _ len views)) _

theorem fee_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z)) :=
  let n := pq.add (PolyBound.const 1)
  scan_poly n ((((scan_poly n (PolyBound.const 16)).add (BoundedProfile.poly pm pq ph)).add
    ((forbid_poly pq).add (gate_poly pm pq ph))).add ((pm.add pq).add (PolyBound.const 12)))

end Pricing

end Native

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
