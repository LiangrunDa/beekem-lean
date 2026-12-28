module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceBase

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
open Replay (anchor anchor_steps book book_steps book_value bookFee book_poly checkBook
  checkBook_iff checkBook_steps checkFee check_poly)

open Select.Meter.Log (testAll testAll_value testAll_steps testBound test_poly)
open Lottery.Audit (wallet wallet_value wallet_steps walletBound wallet_poly)
open Replay.Mixed (Seed encode)

variable {L : Nat} (c : Fin L → Seed m q h) (i : Slot q) (k : Nat) (t : Transcript (User m))

def avoid (F : Checks m q) : Tick Bool :=
  testAll L fun j ↦
    let check := F (encode i (c j))
    ⟨!check.value,check.steps + (m+q+8)⟩

theorem avoid_iff {F : Checks m q} (ok : Reads E F) :
    (avoid c i F).value = true ↔ ∀ j, ¬ E.Valid (encode i (c j)) := by
  simp only [avoid,testAll_value,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.not_eq_true',← Bool.not_eq_true]
  exact forall_congr' fun _ ↦ not_congr (ok _)

def avoidFee (m q L u : Nat) := testBound L (u + (m+q+8))

theorem avoid_steps {F : Checks m q} (small : ∀ M, (F M).steps ≤ u) :
    (avoid c i F).steps ≤ avoidFee m q L u := by
  apply testAll_steps
  intro j
  exact Nat.add_le_add_right (small _) _

def absent : Tick Bool :=
  let start := anchor t.log
  if start.value ≤ q+1 then
    let data := extract t.log
    let tags := HeaderLog.label (Evidence.separate m q h)
    let ms := Replay.book tags t.dag t.log
    let out := wallet (Profile.entire m q) data.value k
    let chk := avoid c i (fun M ↦ checkBook tags M k ms.value data.value)
    ⟨!out.value && chk.value,start.steps + 3 +
      (data.steps + ms.steps + out.steps + chk.steps + 5)⟩
  else ⟨false,start.steps + 3⟩

theorem absent_iff (small : (anchor t.log).value ≤ q+1) :
    (absent c i k t).value = true ↔ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
      ∀ j, ¬ (Evidence.byLog q h k t).Valid (encode i (c j)) := by
  simp only [absent,small,ite_true,extract_value,book_value,wallet_value,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,Scan.outsideWallet_iff]
  exact and_congr_right (fun _ ↦ avoid_iff c i (E := Evidence.byLog q h k t)
    (fun M ↦ checkBook_iff _ M k t))

def absentFee (m q h L : Nat) := Lottery.Audit.readBound (q+1) + 3 +
  (extractBound (q+1) + bookFee q + walletBound q (q+1) +
    avoidFee m q L (checkFee q (count m q h)) + 5)

theorem absent_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (absent c i k t).steps ≤ absentFee m q h L := by
  have start := Nat.add_le_add_right (anchor_steps t.log len) 3
  unfold absent absentFee
  dsimp only
  split
  next small =>
    have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
      rw [extract_value]
      exact Meter.Log.fits len views
    refine Nat.add_le_add start (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (extract_steps len) (book_steps _ _ _ len small))
      (wallet_steps _ _ k fit)) (avoid_steps c i ?_)) 5)
    intro M
    rw [book_value]
    exact checkBook_steps _ M k t fit
  exact start.trans (Nat.le_add_right _ _)

theorem absent_poly {m q h L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) :
    PolyBound (fun z ↦ absentFee (m z) (q z) (h z) (L z)) :=
  let len := pq.add (PolyBound.const 1)
  let check := check_poly pq (Wide.Correct.count_poly pm pq ph)
  let avoidCost := test_poly pl (check.add ((pm.add pq).add (PolyBound.const 8)))
  ((Lottery.Audit.read_poly len).add (PolyBound.const 3)).add
    (((((extract_poly len).add (book_poly pq)).add (wallet_poly pq len)).add avoidCost).add
      (PolyBound.const 5))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow
