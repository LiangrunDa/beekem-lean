module

public import Proofs.BeeKEM.Security.LotteryCostSwitch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing.Compile

open Cost (Tick ViewBound scanBound scan_poly)
open Select.Meter (first_value first_steps)
open Meter.Log (allMarked allMarkedBound allMarked_steps allMarked_iff allMarked_poly)
open Audit (least_value least_steps leastBound least_poly pins pins_value pins_length
  pins_steps pinsBound pins_poly allClear allClear_value allClear_steps allClearBound allClear_poly)

variable {m q L : Nat} (F : Profiles m q L) (d k : Nat) (i : Slot q) (t : Transcript (User m))

def choose : Tick (Option (Fin L)) :=
  let xs := pins i k t
  let mask := Audit.least t.dag t.log i
  let picked := Select.Meter.first (fun a ↦ candidate (F i a) xs.value mask.value d) (List.finRange L)
  ⟨picked.value, xs.steps + mask.steps + picked.steps + 4*L + 3⟩

theorem choose_value : (choose F d k i t).value = pick F d k i t := by
  simp only [choose, first_value, candidate_value, pins_value, least_value,
    pick]
  rfl

def width (m q : Nat) := m+1+(q+1)

def chooseBound (m q L : Nat) := pinsBound m q + leastBound m q (q+1) +
  scanBound L (candidateBound m q (width m q)) + 4*L + 3

theorem choose_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (choose F d k i t).steps ≤ chooseBound m q L := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (4*L)
  apply Nat.add_le_add (Nat.add_le_add (pins_steps i k t len views)
    (least_steps t.dag t.log i len views))
  exact first_steps List.length_finRange.le fun _ _ ↦
    candidate_steps _ _ _ _ (pins_length _ _ _)

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))

theorem choose_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) :
    PolyBound (fun z ↦ chooseBound (m z) (q z) (L z)) :=
  let prep := (pins_poly pm pq).add (least_poly pm pq (pq.add (PolyBound.const 1)))
  let search := scan_poly pl (candidate_poly pm pq (width_poly pm pq))
  ((prep.add search).add ((PolyBound.const 4).mul pl)).add (PolyBound.const 3)

def available : Tick Bool :=
  allMarked k t fun j ↦ (choose F d k j t).map Option.isSome

theorem available_iff : (available F d k t).value = true ↔
    ∀ j : Slot q, Screen.Accept k j.val t → ∃ a, Accepts F d k j t a := by
  simp only [available, allMarked_iff, Tick.map, choose_value, found]

def availableBound (m q L : Nat) := allMarkedBound q (chooseBound m q L + 1)

theorem available_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (available F d k t).steps ≤ availableBound m q L :=
  allMarked_steps _ _ _ len views fun j ↦ Nat.add_le_add_right (choose_steps F d k j t len views) 1

theorem available_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) :
    PolyBound (fun z ↦ availableBound (m z) (q z) (L z)) :=
  allMarked_poly pq ((choose_poly pm pq pl).add (PolyBound.const 1))

def pass : Tick Bool :=
  (allClear q k t).both (available F d k t)

theorem pass_value : (pass F d k t).value = test F d k t := by
  rw [Bool.eq_iff_iff, pass, Tick.both_true, allClear_value, available_iff, test_iff]

def passBound (m q L : Nat) := allClearBound m q + availableBound m q L + 1

theorem pass_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (pass F d k t).steps ≤ passBound m q L :=
  Nat.add_le_add_right (Nat.add_le_add (allClear_steps k q t len views)
    (available_steps F d k t len views)) 1

theorem pass_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) :
    PolyBound (fun z ↦ passBound (m z) (q z) (L z)) :=
  ((allClear_poly pm pq).add (available_poly pm pq pl)).add (PolyBound.const 1)

variable (r : Number m q L d)

def checkSeed : Tick Bool :=
  let z := finProdFinEquiv.symm r
  let which := choose F d k i t
  let xs := pins i k t
  let mask := Audit.least t.dag t.log i
  let hit := compare (F i z.1) xs.value mask.value z.2
  ⟨decide (which.value = some z.1) && hit.value,
    which.steps + xs.steps + mask.steps + hit.steps + 10⟩

theorem checkSeed_value : (checkSeed F d k i t r).value = select F d k i t r := by
  simp only [checkSeed, choose_value, compare_value, pins_value, least_value,
    select, matchesAt, reference]

def seedBound (m q L d : Nat) :=
  chooseBound m q L + pinsBound m q + leastBound m q (q+1) + comparePrice m q (width m q) d + 10

theorem checkSeed_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (checkSeed F d k i t r).steps ≤ seedBound m q L d := by
  apply Nat.add_le_add_right _ 10
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add (choose_steps F d k i t len views)
      (pins_steps i k t len views)) (least_steps _ _ _ len views)
  · exact compare_steps _ _ _ _ (pins_length _ _ _)

theorem seed_poly {m q L d : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pd : PolyBound d) :
    PolyBound (fun z ↦ seedBound (m z) (q z) (L z) (d z)) :=
  let one := PolyBound.const 1
  let prep := ((choose_poly pm pq pl).add (pins_poly pm pq)).add (least_poly pm pq (pq.add one))
  (prep.add (compare_price_poly pm pq (width_poly pm pq) pd)).add (PolyBound.const 10)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing.Compile
