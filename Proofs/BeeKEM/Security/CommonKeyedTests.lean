module

public import Proofs.BeeKEM.Security.CommonKeyedProgram
public import Proofs.BeeKEM.Security.CommonKeyedRecover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

namespace Policy

variable (F : Family P m q h B) (D : Policy P m q h B)

def cells (k : Nat) (p : Bool) : Panels P m q h (Size m q B) :=
  fun r t T ↦ if p then Mass.probe ((F t).design T k) (Mass.any m) r else cell ((F t).design T k) r

theorem cells_mask (k : Nat) (p : Bool) (r : Fin (Size m q B)) (t : Slot q → P.PK)
    (T : Table P m q h) : (cells F k p r t T).mask = mask r := by
  cases p <;> rfl

theorem selected (k : Nat) (p : Bool) (r : Fin (Size m q B)) (t : Slot q → P.PK)
    (T : Table P m q h) {u : Transcript (User m)} (hit : (cells F k p r t T).Accept u) :
    u.guess = true ∧ ((F t).design T k).choose u r = true := by
  cases p
  · obtain ⟨⟨score,_⟩,take⟩ := (cell_iff ..).mp hit
    exact ⟨score.2,take⟩
  · obtain ⟨⟨⟨pass,_⟩,_⟩,take⟩ := (Mass.probe_iff ..).mp hit
    exact ⟨pass,take⟩

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (e : P.SK ↪ Bits n)

def locate := checked e (search F hh g fill k A pad).decoder

theorem conforms (p : Bool) :
    Conforms (locate F hh g fill k A pad e)
      (active mask (cells F k p) k hh g fill A pad) := by
  apply SafeComplete.checked_conforms
  intro j b r v clean yes
  let T := view (mask r) j v
  let c := cells F k p r v.tags T
  change (if c.mask.row j then _ else false) = true at yes
  split at yes
  · have hit : c.test (transcript c.mask hh g fill k A pad j b v) = true := yes
    rw [show c.mask = mask r from cells_mask ..] at hit
    have both := selected F k p r v.tags T hit
    exact recover k F hh g fill A pad j b r v clean both.1 both.2
  · contradiction

open AllowedTargets

def original (player : Player P n m) (p : Bool) :
    Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (B*(q+1)) :=
  let a := if p then Mass.track player else player
  let U := fun _ : Slot q → P.PK ↦ D
  combine (Keyed.original mask (cells U k p) k
    (locate U hh (plain e) fill k (fun _ ↦ a) pad e) hh fill pad e a)

def exported (enc : P.DK → Bits n) (player : Derived.Tagged P n m q) (p : Bool) :
    Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (B*(q+1)) :=
  let a := if p then Mass.tracked player else player
  combine (Keyed.exported mask (cells F k p) k (locate F hh (derived enc) fill k a pad e)
    hh fill pad enc a)

theorem aligned (player : Player P n m) (p : Bool) (i : Fin (B*(q+1))) (b : Bool) :
    (D.original hh fill k pad e player p i b).Aligned := by
  let a := if p then Mass.track player else player
  exact Keyed.aligned _ _ _ _ _ _ _ (finProdFinEquiv.symm i).2 b
    (conforms (fun _ ↦ D) hh (plain e) fill k (fun _ ↦ a) pad e p) (finProdFinEquiv.symm i).1

end Policy

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
