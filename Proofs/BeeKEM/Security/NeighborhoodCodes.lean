module

public import Proofs.BeeKEM.Security.GeneralSelectLatestScan
public import Proofs.BeeKEM.Security.SelectFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L R : Nat}

abbrev Coord (m q : Nat) := User m ⊕ Slot q

def radix (m q : Nat) := (m+1) + (q+1) + 1

def size (m q R : Nat) := radix m q ^ R

theorem positive (m q R : Nat) : 0 < size m q R := Nat.pow_pos (Nat.succ_pos _)

def symbol (m q : Nat) : Fin (radix m q) ≃ Option (Coord m q) :=
  (finSuccEquiv _).trans (Equiv.optionCongr finSumFinEquiv.symm)

def unpack (m q R : Nat) (c : Fin (size m q R)) (j : Fin R) : Option (Coord m q) :=
  symbol m q (finFunctionFinEquiv.symm c j)

theorem onto (f : Fin R → Option (Coord m q)) :
    ∃ c, unpack m q R c = f := by
  refine ⟨finFunctionFinEquiv (fun j ↦ (symbol m q).symm (f j)), ?_⟩
  funext j
  simp [unpack]

def changes (m q R : Nat) (c : Fin (size m q R)) : Finset (Coord m q) :=
  Finset.univ.filter (fun a ↦ ∃ j, unpack m q R c j = some a)

theorem card_changes (c : Fin (size m q R)) : (changes m q R c).card ≤ R := by
  have le : (changes m q R c).card ≤ (Finset.univ.image (unpack m q R c)).card := by
    apply Finset.card_le_card_of_injOn some _ (Option.some_injective _).injOn
    intro a ha
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  exact le.trans (Finset.card_image_le.trans (by simp))

theorem code (s : Finset (Coord m q)) (few : s.card ≤ R) :
    ∃ c, changes m q R c = s := by
  let f : Fin R → Option (Coord m q) := fun j ↦
    if h : j.val < s.card then some (s.equivFin.symm ⟨j.val,h⟩).val else none
  obtain ⟨c, eq⟩ := onto f
  refine ⟨c, ?_⟩
  ext a
  simp only [changes, Finset.mem_filter, Finset.mem_univ, true_and, eq]
  constructor
  · rintro ⟨j, hit⟩
    unfold f at hit
    split at hit
    · exact Option.some.inj hit ▸ (s.equivFin.symm _).property
    · contradiction
  · intro ha
    let t : s := ⟨a, ha⟩
    refine ⟨Fin.castLE few (s.equivFin t), ?_⟩
    simp [f, (s.equivFin t).isLt, t]

theorem poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (R : Nat) :
    PolyBound (fun z ↦ size (m z) (q z) R) := by
  have pr : PolyBound (fun z ↦ radix (m z) (q z)) :=
    ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))).add (PolyBound.const 1)
  induction R with
  | zero => simpa only [size, pow_zero] using PolyBound.const 1
  | succ R ih => simpa only [size, pow_succ] using ih.mul pr

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood
