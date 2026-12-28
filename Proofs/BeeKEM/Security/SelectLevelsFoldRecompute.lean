module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRoutine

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

namespace Eval

variable (r : Routine C test)
variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Tagged P m n q σ) (pad : Bits n) (i j : Slot q) (b : Bool)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P) (d : Fin h → Bits n)

def advance (M : Profile m q) : Tick (Profile m q) :=
  let tr := Charge.capture hh g fill k A pad i j b pool w aux vs d M
  let choice := r.read.run tr.value
  let up := Charge.scan (C.mask choice.value) hh tr.value
  ⟨up.value,tr.steps + up.steps + 3 + choice.steps + (m+q+8)⟩

theorem advance_value (M : Profile m q) :
    (advance r hh g fill k A pad i j b pool w aux vs d M).value =
      C.step hh (record hh g fill k pad i j b pool w aux
        (Select.Meter.Actor.select A (Function.update (Derived.tags w.1.1.1) j aux)) vs d) M := by
  simp only [advance,Charge.capture_value,r.read.correct]
  exact Charge.scan_value _ hh _ (Charge.record_anchor ..)

def stepFee (m q h p u : Nat) := Charge.advanceFee m q h u + p + (m+q+8)

theorem advance_steps (ok : r.Within p) (price : Select.Meter.Actor.Fits A u)
    (M : Profile m q) :
    (advance r hh g fill k A pad i j b pool w aux vs d M).steps ≤ stepFee m q h p u := by
  have log := Charge.capture_log hh g fill k A pad i j b pool w aux vs d M
  have drive := Charge.capture_steps hh g fill k A pad i j b pool w aux vs d price M
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add drive (Charge.scan_steps _ hh _ log.1 log.2)) 3)
      (ok.1 _ log.1 log.2)) _

def loop : Nat → Tick (Profile m q)
  | 0 => ⟨C.start,m+q+8⟩
  | a+1 =>
    let before := loop a
    let next := advance r hh g fill k A pad i j b pool w aux vs d before.value
    ⟨next.value,before.steps + (next.steps + 3)⟩

theorem loop_value (a : Nat) :
    (loop r hh g fill k A pad i j b pool w aux vs d a).value =
      (C.step hh (record hh g fill k pad i j b pool w aux
        (Select.Meter.Actor.select A (Function.update (Derived.tags w.1.1.1) j aux)) vs d))^[a]
        C.start := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [loop,ih,advance_value,Function.iterate_succ_apply']

theorem loop_steps (ok : r.Within p) (price : Select.Meter.Actor.Fits A u) (a : Nat) :
    (loop r hh g fill k A pad i j b pool w aux vs d a).steps ≤
      m+q+8 + a*(stepFee m q h p u+3) := by
  induction a with
  | zero => simp [loop]
  | succ a ih =>
    rw [loop,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add ih (Nat.add_le_add_right
      (advance_steps r hh g fill k A pad i j b pool w aux vs d ok price _) _)

end Eval

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
