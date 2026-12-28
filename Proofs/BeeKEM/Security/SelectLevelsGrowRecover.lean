module

public import Proofs.BeeKEM.Security.SelectLevelsGrowFill

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h}

open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly some_value)
open Replay (anchor anchor_steps book_steps book_value bookFee book_poly checkBook
  checkBook_iff checkBook_steps checkFee check_poly)

variable (same : HeaderLog.Equality m q h) (k : Nat) (t : Transcript (User m))

def reconstruct : Tick (Option (Profile m q)) :=
  let start := anchor t.log
  if start.value ≤ q+1 then
    let data := extract t.log
    let tags := HeaderLog.label same
    let ms := Replay.book tags t.dag t.log
    let opt := fill (fun M ↦ checkBook tags M k ms.value data.value) h (q+1)
    ⟨some opt.value,start.steps + 3 + (data.steps + ms.steps + opt.steps + 4)⟩
  else ⟨none,start.steps + 3⟩

theorem reconstruct_value (small : (anchor t.log).value ≤ q+1) :
    (reconstruct same k t).value = some (Evidence.observe k t same).optimal := by
  simp only [reconstruct,small,ite_true,extract_value,book_value]
  exact congrArg some (fill_value (E := Evidence.observe k t same)
    (fun M ↦ checkBook_iff (HeaderLog.label same) M k t) (q+1))

def fee (m q h : Nat) := Lottery.Audit.readBound (q+1) + 3 +
  (extractBound (q+1) + bookFee q + fillFee m q h (checkFee q (count m q h)) (q+1) + 4)

theorem reconstruct_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (reconstruct same k t).steps ≤ fee m q h := by
  have start := Nat.add_le_add_right (anchor_steps t.log len) 3
  unfold reconstruct fee
  dsimp only
  split
  next small =>
    have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
      rw [extract_value]
      exact Meter.Log.fits len views
    refine Nat.add_le_add start (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (extract_steps len) (book_steps _ _ _ len small)) (fill_steps ?_ _ _)) 4)
    intro M
    rw [book_value]
    exact checkBook_steps _ M k t fit
  exact start.trans (Nat.le_add_right _ _)

theorem poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z)) :=
  let len := pq.add (PolyBound.const 1)
  let check := check_poly pq (Wide.Correct.count_poly pm pq ph)
  ((Lottery.Audit.read_poly len).add (PolyBound.const 3)).add
    ((((extract_poly len).add (book_poly pq)).add (fill_poly pm pq ph check len)).add
      (PolyBound.const 4))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow
