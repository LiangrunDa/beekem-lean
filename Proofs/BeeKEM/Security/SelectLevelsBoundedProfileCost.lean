module

public import Proofs.BeeKEM.Security.SelectLevelsBoundedProfileRecover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains required Feasible)
open Neighborhood (Coord value)

variable {E : Evidence m q h} {B M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h} {x : User m} {a : Coord m q}

open Grow (Reads)
open Select.Meter.Log (testAll testAll_steps testAll_value testBound test_poly)
variable {F : Grow.Checks m q}

def unitFee (m q h u : Nat) := askFee m q h u + (m+q+8)

def recoverFee (m q h u : Nat) :=
  let v := unitFee m q h u
  ((m+1)*(v+3)+2) + ((q+1)*((1+h*(v+4))+3)+2) + 1

theorem init_steps (small : ∀ M, (F M).steps ≤ u) (h : Nat) (i : Slot q) (x : User m) :
    (init F h i x).steps ≤ unitFee m q h u :=
  Nat.add_le_add_right (ask_steps small h i _) _

theorem row_steps (small : ∀ M, (F M).steps ≤ u) (h : Nat) (i j : Slot q) (d : Nat) :
    (row F h i j d).steps ≤ unitFee m q h u := by
  cases d with
  | zero => simp only [row,unitFee]; omega
  | succ r => exact Nat.add_le_add_right (ask_steps small h i _) _

theorem recover_steps (small : ∀ M, (F M).steps ≤ u) (h : Nat) (i : Slot q) :
    (recover F h i).steps ≤ recoverFee m q h u :=
  Nat.add_le_add_right (Nat.add_le_add
    (Cost.Path.table_steps (init_steps small h i))
    (Cost.Path.table_steps (fun j ↦ Grow.best_steps (row_steps small h i j) h))) _

theorem recover_poly {m q h u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pu : PolyBound u) :
    PolyBound (fun z ↦ recoverFee (m z) (q z) (h z) (u z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let v := (ask_poly pm pq ph pu).add ((pm.add pq).add (PolyBound.const 8))
  let ini := ((pm.add one).mul (v.add three)).add two
  let each := one.add (ph.mul (v.add (PolyBound.const 4)))
  (ini.add (((pq.add one).mul (each.add three)).add two)).add one

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile
