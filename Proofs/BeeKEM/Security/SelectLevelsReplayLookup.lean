module

public import Proofs.BeeKEM.Security.SelectLevelsReplayOffers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)
open Cost (someOf someOf_steps ViewBound)
open Select.Meter.Log (Tables records testAll testAll_steps testAll_value testBound test_poly
  extract extract_value extractBound extract_steps extract_poly some_value)
open Lottery.Audit (wallet wallet_value wallet_steps walletBound wallet_poly)

variable {L : Type} [DecidableEq L] (z : Tags L m q h) (M : Profile m q)
    (k : Nat) (t : Transcript (User m))

def lookup (ms : HeaderLog.Log L m) (data : Tables m) (i : Slot q) : Tick Bool :=
  let up := someOf data.updates fun e ↦ ⟨decide (e.2 = i.val+1),3⟩
  let ps := rows (ms (i.val+1))
  let test := checkRows z M i ps
  ⟨!up.value || test.value,up.steps + test.steps + ps.length*(q+6) + 6⟩

theorem lookup_iff (i : Slot q) :
    (lookup z M (HeaderLog.replay z t.dag t.log (q+1)) (records t.log) i).value = true ↔
      Supports M i ((Evidence.view k t z).inputs i) := by
  simp only [lookup,some_value,records,Bool.or_eq_true,Bool.not_eq_true',checkRows_iff,
    Evidence.view,Evidence.issued,peerRows]
  have guard (b : Bool) (rs : List (List (Finset (Address m q h)))) :
      b = false ∨ Supports M i rs ↔ Supports M i (if b then rs else []) := by
    cases b <;> simp [Supports]
  exact guard _ _

def lookupFee (q N : Nat) := scanBound (q+1) 3 + rowsFee q N + (q+3)*(q+6) + 6

theorem lookup_steps (i : Slot q) {data : Tables m} (fit : Meter.Log.Fits data (q+1)) :
    (lookup z M (HeaderLog.replay z t.dag t.log (q+1)) data i).steps ≤ lookupFee q (count m q h) := by
  obtain ⟨len,boxes⟩ := short_peers z t.dag t.log (i.val+1)
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add _ (Nat.mul_le_mul_right (q+6) len)
  apply Nat.add_le_add _ (checkRows_steps z M i len boxes)
  exact someOf_steps fit.updates fun _ _ ↦ le_rfl

def checkBook (ms : HeaderLog.Log L m) (data : Tables m) : Tick Bool :=
  (wallet M.leaves data k).both (testAll (q+1) (lookup z M ms data))

theorem checkBook_iff :
    (checkBook z M k (HeaderLog.replay z t.dag t.log (q+1)) (records t.log)).value = true ↔
      (Evidence.view k t z).Valid M := by
  simp only [checkBook,Tick.both_true,wallet_value,Scan.outsideWallet_iff,testAll_value,
    List.all_eq_true,List.mem_finRange,true_implies,lookup_iff z M k t]
  rw [Evidence.wallet (z := z)]
  exact ⟨fun ⟨⟨init,w⟩,s⟩ ↦ ⟨init,fun i ↦ ⟨w i,s i⟩⟩,
    fun ok ↦ ⟨⟨ok.1,fun i ↦ (ok.2 i).1⟩,fun i ↦ (ok.2 i).2⟩⟩

def checkFee (q N : Nat) := walletBound q (q+1) + testBound (q+1) (lookupFee q N) + 1

theorem checkBook_steps {data : Tables m} (fit : Meter.Log.Fits data (q+1)) :
    (checkBook z M k (HeaderLog.replay z t.dag t.log (q+1)) data).steps ≤ checkFee q (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add (wallet_steps M.leaves data k fit)
    (testAll_steps (fun i ↦ lookup_steps z M t i fit))) _

theorem check_poly {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ checkFee (q z) (N z)) :=
  let u := pq.add (PolyBound.const 1)
  let cap := (pq.add (PolyBound.const 3)).mul (pq.add (PolyBound.const 6))
  let fee := (((scan_poly u (PolyBound.const 3)).add (rows_poly pq pn)).add cap).add
    (PolyBound.const 6)
  ((wallet_poly pq u).add (test_poly u fee)).add (PolyBound.const 1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
