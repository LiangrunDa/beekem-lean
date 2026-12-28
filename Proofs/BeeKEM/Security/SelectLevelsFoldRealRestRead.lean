module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestData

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

open Select.Meter.Log (extract extract_value extract_steps extract_poly)
open Lottery.Audit (wallet wallet_value wallet_steps wallet_poly)

def Pass (f : Cuts.Rule m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Full hh k i t ∧ (data hh k i t).test f = true

theorem moves {f : Cuts.Rule m q} (sim : Follows t r) (yes : Pass f hh k i t) : Pass f hh k i r := by
  rw [Pass,← full hh sim,← same hh sim]
  exact yes

variable (f : Cuts.Rule m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))

def test (M : Profile m q) : Tick Bool :=
  let log := extract t.log
  let guard := wallet M.leaves log.value k
  let a := Cuts.read hh k i t
  ⟨guard.value && a.value.test f,log.steps + guard.steps + 5 +
    (a.steps + boardFee m q + 24*(m+q+4)^2)⟩

theorem tested (ok : present h i t) :
    (test f hh k i t (required hh i t)).value = true ↔ Pass f hh k i t := by
  simp only [test,extract_value,wallet_value,Scan.outsideWallet_iff,Bool.and_eq_true,
    read hh ok,Pass,Full,TracePlan.full_iff hh,(ready hh ok).2,true_and]

theorem test_steps (M : Profile m q) (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (test f hh k i t M).steps ≤ forbidFee q + gateFee m q h := by
  have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
    rw [extract_value]
    exact Meter.Log.fits len views
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (extract_steps len) (wallet_steps M.leaves _ k fit)) 5)
    (gate_steps hh k i f t len views)

def checkOne : Tick Bool :=
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let L := BoundedProfile.least h i t
  let M := L.value.getD ⟨fun _ ↦ false,fun _ ↦ 0⟩
  let y := test f hh k i t M
  ⟨!mark || (!L.value.isSome || y.value),
    scanBound t.log.length 16 + L.steps + y.steps + (m+q+12)⟩

theorem one :
    (checkOne f hh k i t).value = true ↔
      Screen.Marked i.val t → present h i t → Pass f hh k i t := by
  simp only [checkOne,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    Screen.marked_iff,← imp_iff_not_or]
  refine forall_congr' fun _ ↦ forall_congr' fun ok ↦ ?_
  obtain ⟨small,good⟩ := ready hh ok
  rw [BoundedProfile.least_some hh small good,Option.getD_some,tested f hh k i t ok]

end Pricing

end Native

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
