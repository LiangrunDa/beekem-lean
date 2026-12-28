module

public import Proofs.BeeKEM.Security.SelectLevelsNearbySearch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

open Cost (Tick ViewBound scanBound scan_poly)
open Select.Meter.Log (records extract extract_value extractBound extract_steps extract_poly)
open Select.Meter (first first_steps first_value Classifier)

namespace Deck

variable {L : Nat} (C : Deck m q h L) (hh : 0 < h) (k R : Nat) (i : Slot q)
    (t : Transcript (User m))

def pickFee (q L : Nat) :=
  scanBound L (Biased.budgetBound (q+1) + 2 + 1) + 4*L + 2

def fee (q N L : Nat) := Lottery.Audit.readBound (q+1) + 3 +
  (extractBound (q+1) + matrixFee q N L 1 + pickFee q L + 3)

theorem pick_steps (data : Fin 1 → Fin L → Bool) (len : t.log.length ≤ q+1) :
    (C.pick R i t data).steps ≤ pickFee q L := by
  unfold pick pickFee
  refine Nat.add_le_add_right (Nat.add_le_add_right
    (first_steps List.length_finRange.le ?_) _) _
  intro a _
  exact Nat.add_le_add_right (Nat.add_le_add_right (Biased.budget_steps _ R i t len) _) _

theorem steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (C.lookup hh k R i t).steps ≤ fee q (count m q h) L := by
  have start := Nat.add_le_add_right (anchor_steps t.log len) 3
  unfold lookup fee
  dsimp only
  split
  next small =>
    have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
      rw [extract_value]
      exact Meter.Log.fits len views
    exact Nat.add_le_add start (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (extract_steps len) (matrix_steps hh k (C.profile i)
        (Mixed.models m q h) t len small fit)) (C.pick_steps R i t _ len)) _)
  exact start.trans (Nat.le_add_right _ _)

theorem fee_poly {q N L : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N)
    (pl : PolyBound L) : PolyBound (fun z ↦ fee (q z) (N z) (L z)) :=
  let one := PolyBound.const 1
  let u := pq.add one
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let cost := ((Biased.budget_poly u).add two).add one
  let pick := ((scan_poly pl cost).add ((PolyBound.const 4).mul pl)).add two
  ((Lottery.Audit.read_poly u).add three).add
    ((((extract_poly u).add (matrix_poly pq pn pl one)).add pick).add three)

def groups : Groups m q (L+1) :=
  ⟨fun _ t ↦ Wallet.label (C.lookup hh k R i t).value,
    Fin.cases (Profile.rowsOf h (Profile.entire m q)) (C.profile i)⟩

theorem deep (r : Fin (L+1)) : h ≤ ((C.groups hh k R i).profile r).keep i := by
  cases r using Fin.cases
  · simp [groups,Profile.rowsOf,Profile.entire]
  exact (Mixed.deep i _).ge

def classifier : Classifier (C.groups hh k R i).part where
  run _ t :=
    let result := C.lookup hh k R i t
    ⟨Wallet.label result.value,result.steps + 4⟩
  correct _ _ := rfl

theorem within : (C.classifier hh k R i).Within (fee q (count m q h) L + 4) :=
  fun _ t len views ↦ Nat.add_le_add_right (C.steps hh k R i t len views) _

end Deck

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
