module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineCapture

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Charge

open Cost (Tick ViewBound)
open Select.Common.Compile (Checker)
open Select.Meter (load load_value)
open Select.Meter.Actor (Tagged)
open Wide.Meter (Cache)
open Levels.Meter

variable {σ : Type} {u p : Nat}

variable (F : Mask m q)
variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Tagged P m n q σ) (pad : Bits n) (i j : Slot q) (b : Bool)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P) (d : Fin h → Bits n)

def advance (M : Profile m q) : Tick (Profile m q) :=
  let view := capture hh g fill k A pad i j b pool w aux vs d M
  let next := scan F hh view.value
  ⟨next.value,view.steps + next.steps + 3⟩

theorem advance_value (c : Code F h) :
    (advance F hh g fill k A pad i j b pool w aux vs d c.profile).value =
      (respond hh (trial hh g fill k pad i j b pool w aux
        (Select.Meter.Actor.select A (Function.update (Derived.tags w.1.1.1) j aux)) vs d) c).profile := by
  simp only [advance,capture_value]
  exact scan_value F hh _ (record_anchor ..)

def advanceFee (m q h u : Nat) :=
  driveBound q h (count m q h) 1 u + scanFee m q h + 3

theorem advance_steps (price : Select.Meter.Actor.Fits A u) (M : Profile m q) :
    (advance F hh g fill k A pad i j b pool w aux vs d M).steps ≤ advanceFee m q h u := by
  have log := capture_log hh g fill k A pad i j b pool w aux vs d M
  exact Nat.add_le_add_right (Nat.add_le_add (capture_steps hh g fill k A pad i j b pool w aux vs d price M)
    (scan_steps F hh _ log.1 log.2)) _

def loop : Nat → Tick (Profile m q)
  | 0 => ⟨(Code.seed F hh).profile,m+q+8⟩
  | r+1 =>
    let before := loop r
    let next := advance F hh g fill k A pad i j b pool w aux vs d before.value
    ⟨next.value,before.steps + (next.steps + 3)⟩

theorem loop_value (r : Nat) :
    (loop F hh g fill k A pad i j b pool w aux vs d r).value =
      ((respond hh (trial hh g fill k pad i j b pool w aux
        (Select.Meter.Actor.select A (Function.update (Derived.tags w.1.1.1) j aux)) vs d))^[r] (Code.seed F hh)).profile := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [loop,ih,Function.iterate_succ_apply']
    exact advance_value F hh g fill k A pad i j b pool w aux vs d _

theorem loop_steps (price : Select.Meter.Actor.Fits A u) (r : Nat) :
    (loop F hh g fill k A pad i j b pool w aux vs d r).steps ≤ m+q+8 + r*(advanceFee m q h u+3) := by
  induction r with
  | zero => simp [loop]
  | succ r ih =>
    rw [loop,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add ih (Nat.add_le_add_right (advance_steps F hh g fill k A pad i j b pool w aux vs d price _) _)

theorem advance_poly {m q h u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pu : PolyBound u) :
    PolyBound (fun z ↦ advanceFee (m z) (q z) (h z) (u z)) :=
  let drive := drive_poly pq ph (Wide.Correct.count_poly pm pq ph) (PolyBound.const 1) pu
  (drive.add (scan_poly pm pq ph)).add (PolyBound.const 3)

end Charge

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
