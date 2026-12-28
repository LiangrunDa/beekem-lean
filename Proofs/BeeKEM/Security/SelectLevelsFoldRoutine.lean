module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBallot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Cost (Tick ViewBound)
open Select.Common.Compile (Checker)
open Select.Meter.Actor (Tagged)

variable {C : Policy m q} {test : Transcript (User m) → Bool} {σ : Type}
    {u p : Nat}

open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly)
open Lottery.Audit (wallet wallet_value wallet_steps walletBound wallet_poly)

structure Reader (C : Policy m q) where
  run : Transcript (User m) → Tick (Rows q)
  correct : ∀ t, (run t).value = C.rows t

def Reader.Within (r : Reader C) (p : Nat) :=
  ∀ t, t.log.length ≤ q+1 → ViewBound t.log (q+1) → (r.run t).steps ≤ p

structure Routine (C : Policy m q) (test : Transcript (User m) → Bool) where
  read : Reader C
  judge : Checker test

namespace Routine

variable (r : Routine C test) (k : Nat) (x : Rows q)

def Within (p : Nat) := r.read.Within p ∧ r.judge.Within q p

def certify : Checker (ballot C test k x) where
  run t :=
    let y := r.read.run t
    let data := extract t.log
    let ok := wallet (C.mask x) data.value k
    let endTest := r.judge.run t
    ⟨decide (y.value = x) && ok.value && endTest.value,
      y.steps + (data.steps + ok.steps + 5) + endTest.steps + (4*(q+1)+m+12)⟩
  correct t := by simp only [ballot,r.read.correct,r.judge.correct,extract_value,wallet_value]

def certFee (m q p : Nat) := p + Cuts.forbidFee q + p + (4*(q+1)+m+12)

theorem cert_steps (ok : r.Within p) : (r.certify k x).Within q (certFee m q p) := by
  intro t len views
  have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
    rw [extract_value]
    exact Meter.Log.fits len views
  have check := Nat.add_le_add_right
    (Nat.add_le_add (extract_steps len) (wallet_steps (C.mask x) _ k fit)) 5
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (ok.1 t len views) check) (ok.2 t len views)) _

theorem cert_poly {m q p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound fun z ↦ certFee (m z) (q z) (p z) :=
  ((pp.add (Cuts.forbid_poly pq)).add pp).add
    ((((PolyBound.const 4).mul (pq.add (PolyBound.const 1))).add pm).add (PolyBound.const 12))

end Routine

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
