module

public import Proofs.BeeKEM.Security.CommonPrograms
public import Proofs.BeeKEM.Security.SelectRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

section RawRate

variable (F : Component m q) (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat)
    (A : Player P n m) (pad : Bits n) (j : Slot q) (b : Bool)

theorem raw_step {S : Sources P Unit} {K : Keys P} (v : Two.Consistent S K) :
    prob F hh (plain e) fill k (fun _ ↦ A) pad S j.val b =
      (rawCells F hh e fill k A pad j b).prob (Plain.supply S n m q h) 0 ∧
    prob F hh (plain e) fill k (fun _ ↦ A) pad S (j.val+1) b =
      (rawCells F hh e fill k A pad j b).prob (Plain.supply S n m q h) h := by
  let M := F.mask
  let d := fun w : Plain.Trial P n m q h ↦
    if M.row j then refreshRaw (scene M K j) j w else w.1.1.1.2
  have law : MeasurePreserving d (Raw.samples (Plain.supply S n m q h) n h (count m q h))
      (Plain.reserve S n m q h) := by
    cases active : M.row j with
    | false =>
      simp only [d, active, Bool.false_eq_true, ↓reduceIte]
      exact Plain.side_preserving S n m q h
    | true =>
      simp only [d, active, ↓reduceIte]
      exact refreshRaw_preserving S j (scene_preserving M S v n h j)
  have each (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
      (now : c = if j.val < s then h else 0) :
      prob F hh (plain e) fill k (fun _ ↦ A) pad S s b =
        (rawCells F hh e fill k A pad j b).prob (Plain.supply S n m q h) c := by
    let E := {w : Plain.Reserve P n m q h | full F hh (plain e) fill k (fun _ ↦ A) pad s b w = true}
    have pre : {w | (rawCells F hh e fill k A pad j b).run c w = true} = d ⁻¹' E := by
      ext w
      exact iff_of_eq (congrArg (· = true) (raw_run F hh e fill k A pad j b K w s c range now))
    rw [Raw.Delivery.prob, pre]
    exact (law.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm
  exact ⟨each _ _ (by omega) (by simp), each _ _ (by omega) (by simp)⟩

end RawRate

section FlexRate

variable (F : Component m q) (hh : 0 < h) (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (j : Slot q) (b : Bool)

theorem flex_step {S : Sources P Unit} {K : Keys P} (v : Two.Consistent S K) (uniformKey : MeasurePreserving enc S.keys (uniform n)) :
    prob F hh (derived enc) fill k A pad S j.val b =
      (flexCells F hh enc fill k A pad j b).prob (Plain.supply S n m q h) 0 ∧
    prob F hh (derived enc) fill k A pad S (j.val+1) b =
      (flexCells F hh enc fill k A pad j b).prob (Plain.supply S n m q h) h := by
  let M := F.mask
  let d := fun w : FlexTrial P n m q h ↦
    if M.row j then refreshFlex enc (scene M K j) j w else w.1.1.1.2
  have law : MeasurePreserving d (Flex.samples (Plain.supply S n m q h) n h (count m q h))
      (Plain.reserve S n m q h) := by
    cases active : M.row j with
    | false =>
      simp only [d, active, Bool.false_eq_true, ↓reduceIte]
      exact sideFlex_preserving S n m q h
    | true =>
      simp only [d, active, ↓reduceIte]
      exact refreshFlex_preserving S j uniformKey (scene_preserving M S v n h j)
  have each (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
      (now : c = if j.val < s then h else 0) :
      prob F hh (derived enc) fill k A pad S s b =
        (flexCells F hh enc fill k A pad j b).prob (Plain.supply S n m q h) c := by
    let E := {w : Plain.Reserve P n m q h | full F hh (derived enc) fill k A pad s b w = true}
    have pre : {w | (flexCells F hh enc fill k A pad j b).run c w = true} = d ⁻¹' E := by
      ext w
      exact iff_of_eq (congrArg (· = true) (flex_run F hh enc fill k A pad j b K w s c range now))
    rw [Flex.Delivery.prob, pre]
    exact (law.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm
  exact ⟨each _ _ (by omega) (by simp), each _ _ (by omega) (by simp)⟩

end FlexRate

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
