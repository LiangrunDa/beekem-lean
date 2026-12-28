module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Charge

open Cost (Tick ViewBound)
open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly)
open Replay (anchor anchor_steps book_steps book_value bookFee book_poly checkBook
  checkBook_iff checkBook_steps checkFee check_poly)

variable (F : Mask m q) (hh : 0 < h) (t : Transcript (User m))

def scan : Tick (Profile m q) :=
  let start := anchor t.log
  if start.value ≤ q+1 then
    let data := extract t.log
    let tags := HeaderLog.label (Evidence.separate m q h)
    let ms := Replay.book tags t.dag t.log
    let opt := Grow.fill (limit F fun M ↦ checkBook tags M 0 ms.value data.value) h (q+1)
    ⟨opt.value,start.steps + 3 + (data.steps + ms.steps + opt.steps + 4)⟩
  else ⟨(Code.seed F hh).profile,start.steps + 3 + (m+q+8)⟩

theorem scan_value (small : (anchor t.log).value ≤ q+1) :
    (scan F hh t).value = (pick F hh t).profile := by
  rw [pick,profile_choose]
  simp only [scan,small,ite_true,extract_value,book_value]
  exact Grow.fill_value (reads (h := h) (t := t)
    (fun M ↦ checkBook_iff (HeaderLog.label (Evidence.separate m q h)) M 0 t) F) (q+1)

def scanFee (m q h : Nat) := Lottery.Audit.readBound (q+1) + 3 +
  (extractBound (q+1) + bookFee q +
    Grow.fillFee m q h (limitFee m q (checkFee q (count m q h))) (q+1) + 4) + (m+q+8)

theorem scan_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (scan F hh t).steps ≤ scanFee m q h := by
  have start := Nat.add_le_add_right (anchor_steps t.log len) 3
  unfold scan scanFee
  dsimp only
  split
  next small =>
    have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
      rw [extract_value]
      exact Meter.Log.fits len views
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine Nat.add_le_add start (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (extract_steps len) (book_steps _ _ _ len small)) (Grow.fill_steps (limit_steps ?_ _) _ _)) 4)
    intro M
    rw [book_value]
    exact checkBook_steps _ M 0 t fit
  exact Nat.add_le_add_right (start.trans (Nat.le_add_right _ _)) _

theorem scan_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ scanFee (m z) (q z) (h z)) :=
  let len := pq.add (PolyBound.const 1)
  let check := limit_poly pm pq (check_poly pq (Wide.Correct.count_poly pm pq ph))
  let loop := Grow.fill_poly pm pq ph check len
  (((Lottery.Audit.read_poly len).add (PolyBound.const 3)).add
    ((((extract_poly len).add (book_poly pq)).add loop).add
      (PolyBound.const 4))).add ((pm.add pq).add (PolyBound.const 8))

end Charge

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
