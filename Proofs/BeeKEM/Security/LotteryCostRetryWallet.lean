module

public import Proofs.BeeKEM.Security.LotteryCostSharingSample
public import Proofs.BeeKEM.Security.RetryEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open Cost (Tick ViewBound scanBound scan_poly)
open Select.Meter (first_value first_steps Classifier)
open Meter.Log (extract extract_value extract_steps extractBound extract_poly
  allMarked allMarkedBound allMarked_steps allMarked_iff allMarked_poly)
open Audit (walletRule walletRule_steps walletRule_value ruleBound rule_poly)

variable {m q L : Nat} (C : Menu m q L) (k : Nat) (i : Slot q) (t : Transcript (User m))

def seek : Tick (Option (Fin L)) :=
  let r := extract t.log
  let out := Select.Meter.first (fun j ↦ walletRule (C.mask i j) t.dag r.value t.log k)
    (List.finRange L)
  ⟨out.value, r.steps + out.steps + 4*L + 3⟩

theorem seek_value : (seek C k i t).value =
    (List.finRange L).find? (fun j ↦ Scan.walletRule k i (C.mask i j) t.dag t.log) := by
  simp only [seek, extract_value, first_value, walletRule_value _ _ _ k i]

theorem seek_iff : (seek C k i t).value.isSome = true ↔ C.CoversWallet k i t := by
  simp only [seek_value, List.find?_isSome, List.mem_finRange, true_and,
    Menu.CoversWallet, Scan.walletRule_iff]

def seekBound (m q L : Nat) :=
  extractBound (q+1) + scanBound L (ruleBound m q (q+1)) + 4*L + 3

theorem seek_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (seek C k i t).steps ≤ seekBound m q L := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (4*L)
  apply Nat.add_le_add (extract_steps len)
  have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
    rw [extract_value]
    exact Meter.Log.fits len views
  exact first_steps List.length_finRange.le fun _ _ ↦ walletRule_steps _ _ _ _ _ len fit

theorem seek_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ seekBound (m z) (q z) (L z)) :=
  let n := pq.add (PolyBound.const 1)
  let scan := scan_poly pl (rule_poly pm pq n)
  (((extract_poly n).add scan).add ((PolyBound.const 4).mul pl)).add (PolyBound.const 3)

def covered : Tick Bool := allMarked k t fun j ↦ (seek C k j t).map Option.isSome

theorem covered_value : (covered C k t).value = screen C k t := by
  rw [Bool.eq_iff_iff, screen_iff]
  simp only [covered, allMarked_iff, Tick.map, seek_iff]

def coveredBound (m q L : Nat) := allMarkedBound q (seekBound m q L+1)

theorem covered_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (covered C k t).steps ≤ coveredBound m q L :=
  allMarked_steps _ _ _ len views fun j ↦ Nat.add_le_add_right (seek_steps C k j t len views) 1

theorem covered_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) :
    PolyBound (fun z ↦ coveredBound (m z) (q z) (L z)) :=
  allMarked_poly pq ((seek_poly pm pq pl).add (PolyBound.const 1))

def group : Tick (Fin (L+1)) :=
  let flag := covered C k t
  if flag.value then
    let out := seek C k i t
    ⟨(out.value.getD C.fallback).succ, flag.steps + out.steps + 4⟩
  else ⟨0, flag.steps + 2⟩

def selected : Plan m q (L+1) := Residual.splitPlan (C.byWallet k) (screen C k)

theorem group_value : (group C k i t).value = (selected C k).part i t := by
  simp only [group, covered_value, seek_value, selected, Residual.splitPlan]
  split <;> rfl

def classifier : Classifier (selected C k).part where
  run := group C k
  correct := group_value C k

def groupBound (m q L : Nat) := coveredBound m q L + seekBound m q L + 4

theorem classifier_within : (classifier C k).Within (groupBound m q L) := by
  intro j tr len views
  have pass := covered_steps C k tr len views
  simp only [classifier, group, groupBound]
  split
  · exact Nat.add_le_add_right (Nat.add_le_add pass (seek_steps C k j tr len views)) 4
  · dsimp only
    omega

theorem group_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) :
    PolyBound (fun z ↦ groupBound (m z) (q z) (L z)) :=
  ((covered_poly pm pq pl).add (seek_poly pm pq pl)).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
