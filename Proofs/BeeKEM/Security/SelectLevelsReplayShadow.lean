module

public import Proofs.BeeKEM.Security.SelectLevelsReplayLookup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

variable {L : Type} [DecidableEq L] (hh : 0 < h)
    (z : Tags L m q h) (C : Mask m q) (qs : List (Query (User m))) (k : Nat)

def shadow : Mask m q where
  initial x := !retained z C (z (init x))
  row j := !retained z C (z (focus j ⟨0,hh⟩))

theorem shadow_iff :
    (shadow hh z C).OutsideWallet qs k ↔ HeaderLog.returns hh z C qs k = true := by
  rw [HeaderLog.returns,Scan.walletFor_iff]
  constructor
  · intro ok x s leak a mem
    rcases Scan.mem_walletAddresses.mp mem with ⟨lt,rfl⟩|⟨j,⟨seen,up,lt⟩,rfl⟩
    · by_contra! no
      exact lt.not_ge ((ok x s leak).1 (by simp [shadow,no]))
    by_contra! no
    exact lt.not_ge ((ok x s leak).2 j (by simp [shadow,no]) seen up)
  intro ok x s leak
  constructor
  · intro mark
    by_contra! lt
    have has := ok x s leak _ (Scan.mem_walletAddresses.mpr (.inl ⟨lt,rfl⟩))
    simp [shadow,has] at mark
  intro j mark seen up
  by_contra! lt
  have has := ok x s leak _ (Scan.mem_walletAddresses.mpr (.inr ⟨j,⟨seen,up,lt⟩,rfl⟩))
  simp [shadow,has] at mark

open Lottery.Audit (wallet wallet_value walletBound wallet_steps wallet_poly)
open Select.Meter.Log (Tables records)

variable (M : Profile m q) (t : Transcript (User m)) (same : HeaderLog.Equality m q h)

def inspect (ms : HeaderLog.Log (Classes same) m) (data : Tables m) : Tick Bool :=
  (checkBook (HeaderLog.label same) M 0 ms data).both (wallet (shadow hh (HeaderLog.label same) M.leaves) data k)

theorem inspect_iff :
    (inspect hh k M same (HeaderLog.replay (HeaderLog.label same) t.dag t.log (q+1)) (records t.log)).value =
      true ↔ M.Admitted hh k t same := by
  rw [inspect,Tick.both_true,checkBook_iff,wallet_value,Scan.outsideWallet_iff,shadow_iff]
  rfl

def inspectFee (q N : Nat) := checkFee q N + walletBound q (q+1) + 1

theorem inspect_steps {data : Tables m} (fit : Meter.Log.Fits data (q+1)) :
    (inspect hh k M same (HeaderLog.replay (HeaderLog.label same) t.dag t.log (q+1)) data).steps ≤
      inspectFee q (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add (checkBook_steps (HeaderLog.label same) M 0 t fit)
    (wallet_steps _ data k fit)) _

theorem inspect_poly {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ inspectFee (q z) (N z)) :=
  ((check_poly pq pn).add (wallet_poly pq (pq.add (PolyBound.const 1)))).add (PolyBound.const 1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
