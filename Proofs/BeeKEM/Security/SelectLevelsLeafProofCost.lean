module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofRecover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

open BoundedProfile (exceptInit exceptRow check reads_check check_steps askFee unitFee recoverFee)
variable {F : Grow.Checks m q}

theorem ask_steps (small : ∀ M, (F M).steps ≤ v) (a : Address m q h) (B : Profile m q) :
    (ask F a B).steps ≤ askFee m q h v :=
  Nat.add_le_add_right (Grow.fill_steps (BoundedProfile.check_steps small B) _ _) _

theorem initial_steps (small : ∀ M, (F M).steps ≤ v) (a : Address m q h) (x : User m) :
    (initial F a x).steps ≤ unitFee m q h v :=
  Nat.add_le_add_right (ask_steps small a _) _

theorem row_steps (small : ∀ M, (F M).steps ≤ v) (a : Address m q h) (j : Slot q) (d : Nat) :
    (row F a j d).steps ≤ unitFee m q h v := by
  cases d with
  | zero => simp only [row,unitFee]; omega
  | succ r => exact Nat.add_le_add_right (ask_steps small a _) _

theorem recover_steps (small : ∀ M, (F M).steps ≤ v) (a : Address m q h) :
    (recover F a).steps ≤ recoverFee m q h v :=
  Nat.add_le_add_right (Nat.add_le_add
    (Cost.Path.table_steps (initial_steps small a))
    (Cost.Path.table_steps (fun j ↦ Grow.best_steps (row_steps small a j) h))) _

open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly)
open Replay (anchor anchor_steps book_steps book_value bookFee book_poly checkBook
  checkBook_iff checkBook_steps check_poly)

def read (a : Address m q h) (t : Transcript (User m)) : Tick (Option (Profile m q)) :=
  let start := anchor t.log
  if start.value ≤ q+1 then
    let data := extract t.log
    let tags := HeaderLog.label (Evidence.separate m q h)
    let ms := Replay.book tags t.dag t.log
    let res := recover (fun M ↦ checkBook tags M 0 ms.value data.value) a
    ⟨some res.value,start.steps + 3 + (data.steps + ms.steps + res.steps + 4)⟩
  else ⟨none,start.steps + 3⟩

theorem read_value (run : Replay.RealLog q hh k t) (a : Address m q h) :
    (read a t).value = some (base t a) := by
  simp only [read,Family.FinalTests.anchor_bound run,ite_true,extract_value,book_value]
  exact congrArg some (recover_value run (fun M ↦ checkBook_iff _ M 0 t) a)

def fee (m q h : Nat) := Lottery.Audit.readBound (q+1) + 3 +
  (extractBound (q+1) + bookFee q + recoverFee m q h (Replay.checkFee q (count m q h)) + 4)

theorem read_steps (a : Address m q h) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (read a t).steps ≤ fee m q h := by
  have start := Nat.add_le_add_right (anchor_steps t.log len) 3
  unfold read fee
  dsimp only
  split
  next small =>
    have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
      rw [extract_value]
      exact Meter.Log.fits len views
    refine Nat.add_le_add start (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (extract_steps len) (book_steps _ _ _ len small)) (recover_steps ?_ a)) 4)
    intro M
    rw [book_value]
    exact checkBook_steps _ M 0 t fit
  exact start.trans (Nat.le_add_right _ _)

theorem poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z)) :=
  let len := pq.add (PolyBound.const 1)
  let cost := check_poly pq (Wide.Correct.count_poly pm pq ph)
  ((Lottery.Audit.read_poly len).add (PolyBound.const 3)).add
    ((((extract_poly len).add (book_poly pq)).add (BoundedProfile.recover_poly pm pq ph cost)).add
      (PolyBound.const 4))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
