module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineLoop

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

def accepts (h depth : Nat) (i j : Slot q) (M : Profile m q) :=
  decide (M.keep i = h) && decide (M.keep j = depth)

def output (F : Mask m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (B : Player P n m) (vs : Fin h → Version P) (d : Fin h → Bits n) : Bool :=
  let c := select hh g fill k pad i j b pool w aux B vs d F
  accepts h depth i j c.profile &&
    observe c.profile test hh g fill k pad i j b pool w aux B vs d

namespace Charge

open Cost (Tick)
open Select.Common.Compile (Checker)
open Select.Meter.Actor (Tagged)
open Levels.Meter

variable {σ : Type} {u p : Nat} {test : Transcript (User m) → Bool}
    (F : Mask m q) (depth : Nat) (judge : Checker test)
variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Tagged P m n q σ) (pad : Bits n) (i j : Slot q) (b : Bool)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P) (d : Fin h → Bits n)

def compute : Tick Bool :=
  let c := loop F hh g fill k A pad i j b pool w aux vs d (q+1)
  let z := perform c.value judge hh g fill k A pad i j b pool w aux vs d
  ⟨accepts h depth i j c.value && z.value,c.steps + z.steps + 9⟩

theorem compute_value :
    (compute F depth judge hh g fill k A pad i j b pool w aux vs d).value =
      output F depth test hh g fill k pad i j b pool w aux
        (Select.Meter.Actor.select A (Function.update (Derived.tags w.1.1.1) j aux)) vs d := by
  simp only [compute,loop_value,perform_value]
  rfl

def fee (m q h p u : Nat) :=
  m+q+8 + (q+1)*(advanceFee m q h u+3) + driveBound q h (count m q h) p u + 9

theorem compute_steps (limit : judge.Within q p) (price : Select.Meter.Actor.Fits A u) :
    (compute F depth judge hh g fill k A pad i j b pool w aux vs d).steps ≤ fee m q h p u :=
  Nat.add_le_add_right (Nat.add_le_add (loop_steps F hh g fill k A pad i j b pool w aux vs d price (q+1))
    (perform_steps _ judge hh g fill k A pad i j b pool w aux vs d limit price)) _

theorem poly {m q h p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z) (p z) (u z)) :=
  let beginCost := (pm.add pq).add (PolyBound.const 8)
  let run := (pq.add (PolyBound.const 1)).mul
    ((advance_poly pm pq ph pu).add (PolyBound.const 3))
  let last := drive_poly pq ph (Wide.Correct.count_poly pm pq ph) pp pu
  ((beginCost.add run).add last).add (PolyBound.const 9)

end Charge

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
