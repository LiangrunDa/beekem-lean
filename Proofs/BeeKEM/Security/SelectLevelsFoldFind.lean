module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEvent
public import Proofs.BeeKEM.Security.SelectLevelsGrowReal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

open Cost (Tick ViewBound scanBound scan_poly)
open Select.Meter (first_steps first_value)
open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly)
open Lottery.Audit (wallet wallet_value wallet_steps walletBound wallet_poly)

variable {L : Nat} (F : Mask m q) (hh : 0 < h) (k : Nat) (i : Slot q)
    (t : Transcript (User m))

def probe : Tick Bool :=
  let data := extract t.log
  let safe := wallet F data.value k
  let c := Charge.scan F hh t
  ⟨safe.value && decide (c.value.keep i = h),data.steps + safe.steps + c.steps + 5⟩

theorem probe_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (probe F hh k i t).value = true ↔ Covers F hh k i t := by
  rw [covers_iff run hit.2.2]
  simp only [probe,extract_value,wallet_value,Charge.scan_value F hh t
    (Family.FinalTests.anchor_bound run),Bool.and_eq_true,Scan.outsideWallet_iff,decide_eq_true_eq]

def probeFee (m q h : Nat) :=
  extractBound (q+1) + walletBound q (q+1) + Charge.scanFee m q h + 5

theorem probe_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (probe F hh k i t).steps ≤ probeFee m q h := by
  have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
    rw [extract_value]
    exact Meter.Log.fits len views
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (extract_steps len)
    (wallet_steps F _ k fit)) (Charge.scan_steps F hh t len views)) 5

theorem probe_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) : PolyBound (fun z ↦ probeFee (m z) (q z) (h z)) :=
  let n := pq.add (PolyBound.const 1)
  (((extract_poly n).add (wallet_poly pq n)).add (Charge.scan_poly pm pq ph)).add (PolyBound.const 5)

variable (B : Fin L → Mask m q)

def find : Tick (Option (Fin L)) :=
  let r := Select.Meter.first (fun a ↦ probe (B a) hh k i t) (List.finRange L)
  ⟨r.value,r.steps + 4*L + 2⟩

theorem find_value : (find hh k i t B).value =
    (List.finRange L).find? (fun a ↦ (probe (B a) hh k i t).value) :=
  first_value _ _

theorem find_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (find hh k i t B).value.isSome = true ↔ ∃ a, Covers (B a) hh k i t := by
  simp only [find_value,List.find?_isSome,List.mem_finRange,true_and,probe_iff _ hh k i t run hit]

theorem found (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) {a : Fin L}
    (yes : (find hh k i t B).value = some a) : Covers (B a) hh k i t := by
  rw [find_value] at yes
  have saved := List.find?_some yes
  exact (probe_iff (B a) hh k i t run hit).mp saved

def findFee (m q h L : Nat) := scanBound L (probeFee m q h) + 4*L + 2

theorem find_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (find hh k i t B).steps ≤ findFee m q h L :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (first_steps List.length_finRange.le (fun a _ ↦ probe_steps (B a) hh k i t len views)) _) _

theorem find_poly {m q h L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) :
    PolyBound (fun z ↦ findFee (m z) (q z) (h z) (L z)) :=
  ((scan_poly pl (probe_poly pm pq ph)).add ((PolyBound.const 4).mul pl)).add (PolyBound.const 2)

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
