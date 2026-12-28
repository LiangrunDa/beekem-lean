module

public import Proofs.BeeKEM.Security.LotteryCostFiniteLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open IdealSecret Position
open Meter.Actor (Tagged)
open Cost (Tick ViewBound check_poly)

inductive Check where
  | uncovered
  | overflow (d : Nat)

variable {σ : Type} {P : Suite} {n m q h p : Nat}

def failed (q k : Nat) (t : Transcript (User m)) : Check → Prop
  | .uncovered => Residual.outside (clear q k) k t
  | .overflow d => clear q k t = true ∧ sparse d k (Pins.positions k (q := q)) t = false

def failure (q k : Nat) (t : Transcript (User m)) : Check → Tick Bool
  | .uncovered => missed q k t
  | .overflow d => (allClear q k t).both (((pinScanner m q k).sizes d k t).map Bool.not)

theorem failure_iff (q k : Nat) (t : Transcript (User m)) (T : Check) :
    (failure q k t T).value = true ↔ failed q k t T := by
  cases T with
  | uncovered => exact missed_iff _ _ _
  | overflow d =>
    simp only [failure, Tick.both_true, Tick.map, allClear_value, Scanner.sizes_value,
      Bool.not_eq_true', failed]

theorem uncovered_iff (q k : Nat) (t : Transcript (User m)) :
    ¬ failed q k t .uncovered ↔ (Game.Accept k true t → clear q k t = true) := by
  simp [failed, Residual.outside]

theorem overflow_iff (q k : Nat) (t : Transcript (User m)) (d : Nat) :
    ¬ failed q k t (.overflow d) ↔ (clear q k t = true →
      ∀ i : Slot q, Screen.Accept k i.val t → (Pins.positions k i t).card ≤ d) := by
  simp [failed, sparse_iff]

theorem split_failure (q k d : Nat) (t : Transcript (User m)) :
    Residual.outside (Pins.guess m q d k).ok k t ↔
      failed q k t .uncovered ∨ failed q k t (.overflow d) := by
  change Game.Accept k true t ∧ (clear q k t && sparse d k (Pins.positions k (q := q)) t) = false ↔ _
  by_cases ok : Game.Accept k true t
  · cases hc : clear q k t <;> simp [failed, Residual.outside, hc, ok]
  · have skip : sparse d k (Pins.positions k (q := q)) t = true :=
      (sparse_iff ..).mpr fun _ h ↦ (ok h.1).elim
    simp [failed, Residual.outside, ok, skip]

def fee (m q : Nat) :=
  missedBound m q + (allClearBound m q + (Scanner.sizeBound q (pinsBound m q)+1)+1)

theorem failure_steps (q k : Nat) (t : Transcript (User m)) (T : Check)
    (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (failure q k t T).steps ≤ fee m q := by
  cases T with
  | uncovered => exact (missed_steps _ _ _ len views).trans (Nat.le_add_right _ _)
  | overflow d =>
    have a := allClear_steps k q t len views
    have b := (pinScanner m q k).sizes_steps d k t (pin_steps k) len views
    exact (Nat.add_le_add_right (Nat.add_le_add a (Nat.add_le_add_right b 1)) 1).trans
      (Nat.le_add_left _ _)

theorem fee_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ fee (m z) (q z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let pp := pins_poly pm pq
  let n := pq.add one
  let cover := allClear_poly pm pq
  let lost := (((check_poly n n).add two).add (cover.add one)).add one
  let sizes := Meter.Log.allMarked_poly pq ((pp.add (tally_poly pp)).add two)
  lost.add ((cover.add (sizes.add one)).add one)

variable (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Tagged P m n q σ) (k : Nat) (b : Bool)

def monitor (T : Check) (x : Draw P m q h) (y : Prefix (Bits n) (q+1)) : Tick Bool :=
  let tr := transcript hh fill g pad A k x y (fun _ ↦ b)
  let flag := failure q k tr.value T
  ⟨flag.value, tr.steps + flag.steps + 2⟩

theorem monitor_uncovered (x : Draw P m q h) (y : Prefix (Bits n) (q+1)) :
    monitor hh fill g pad A k b .uncovered x y = run A (setup hh fill g pad) k b x y :=
  (run_record hh fill g pad A k b x y).symm

theorem monitor_iff (T : Check) (x : Draw P m q h) (y : Prefix (Bits n) (q+1)) :
    (monitor hh fill g pad A k b T x y).value = true ↔
      failed q k (transcript hh fill g pad A k x y (fun _ ↦ b)).value T :=
  failure_iff _ _ _ _

def monitorBound (m q h p : Nat) := cost m q h p + fee m q + 2

theorem monitor_steps (actor : Meter.Actor.Fits A p) (T : Check) (x : Draw P m q h)
    (y : Prefix (Bits n) (q+1)) :
    (monitor hh fill g pad A k b T x y).steps ≤ monitorBound m q h p := by
  obtain ⟨len, views⟩ := record_log hh fill g pad A k x y (fun _ ↦ b)
  exact Nat.add_le_add_right (Nat.add_le_add
    (record_steps hh fill g pad A k actor x y (fun _ ↦ b))
    (failure_steps _ _ _ T len views)) 2

theorem monitor_poly {m q h p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) :
    PolyBound (fun z ↦ monitorBound (m z) (q z) (h z) (p z)) :=
  ((cost_poly pm pq ph pp).add (fee_poly pm pq)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest
