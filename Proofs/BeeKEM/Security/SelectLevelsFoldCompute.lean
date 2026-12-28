module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRecompute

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

variable (depth : Nat)
variable (r : Routine C test)
variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Tagged P m n q σ) (pad : Bits n) (i j : Slot q) (b : Bool)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P) (d : Fin h → Bits n)

def compute : Tick Bool :=
  let endState := loop r hh g fill k A pad i j b pool w aux vs d (q+1)
  let x := endState.value.leaves.row
  let z := Charge.compute (C.mask x) depth (r.certify k x) hh g fill k A pad i j b pool w aux vs d
  ⟨z.value,endState.steps + z.steps + (m+4*(q+1)+12)⟩

theorem compute_value :
    (compute depth r hh g fill k A pad i j b pool w aux vs d).value =
      output C depth test hh g fill k pad i j b pool w aux
        (Select.Meter.Actor.select A (Function.update (Derived.tags w.1.1.1) j aux)) vs d := by
  simp only [compute,loop_value,Charge.compute_value]
  rfl

def fee (m q h p u : Nat) :=
  m+q+8 + (q+1)*(stepFee m q h p u+3) +
    Charge.fee m q h (Routine.certFee m q p) u + (m+4*(q+1)+12)

theorem compute_steps (ok : r.Within p) (price : Select.Meter.Actor.Fits A u) :
    (compute depth r hh g fill k A pad i j b pool w aux vs d).steps ≤ fee m q h p u := by
  exact Nat.add_le_add_right (Nat.add_le_add
    (loop_steps r hh g fill k A pad i j b pool w aux vs d ok price (q+1))
    (Charge.compute_steps _ _ _ hh g fill k A pad i j b pool w aux vs d
      (r.cert_steps k _ ok) price)) _

theorem poly {m q h p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z) (p z) (u z)) :=
  let start := (pm.add pq).add (PolyBound.const 8)
  let step := ((Charge.advance_poly pm pq ph pu).add pp).add start
  let len := pq.add (PolyBound.const 1)
  let run := len.mul (step.add (PolyBound.const 3))
  let last := Charge.poly pm pq ph (Routine.cert_poly pm pq pp) pu
  ((start.add run).add last).add ((pm.add ((PolyBound.const 4).mul len)).add (PolyBound.const 12))

end Eval

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
