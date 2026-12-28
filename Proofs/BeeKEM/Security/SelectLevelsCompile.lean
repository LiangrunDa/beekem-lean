module

public import Proofs.BeeKEM.Security.SelectLevelsTrials
public import Proofs.BeeKEM.Security.SelectLevelsRawRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (G : Groups m q L) (hh : 0 < h)

abbrev FlexTape (P : Suite) (n m q h : Nat) :=
  Flex.Private P (Plain.Reserve P n m q h) n h (count m q h)

abbrev RawTape (P : Suite) (n m q h : Nat) :=
  Raw.Private P (Plain.Reserve P n m q h) n h (count m q h)

abbrev RootTape (P : Suite) (n m q h : Nat) :=
  Raw.Side P (Plain.Reserve P n m q h) n h (count m q h)

section FlexTests

variable (enc : P.DK → Bits n) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (pad : Bits n) (i : Slot q)

def flexAt (r : Fin L) (a : Fin (i.val+1)) (b : Bool) :=
  flexCell (G.profile r) (judge G.part k i r) hh fill k A pad i (Fin.castLE i.isLt a) b enc

def flexKeys : Trials L (i.val+1) h (Batch.HKR P (FlexTape P n m q h)) :=
  fun r a b l ↦
    let D := flexAt G hh enc fill k A pad i r a b
    (rowSource (G.profile r) (Fin.castLE i.isLt a)).hk l (D.nike l)

def flexCipher : Trials L (i.val+1) h (Batch.CPA P (FlexTape P n m q h)) :=
  fun r a b l ↦
    let D := flexAt G hh enc fill k A pad i r a b
    (rowSource (G.profile r) (Fin.castLE i.isLt a)).se l (D.se l)

theorem flex_allows (len : P.SK → Nat) (fixed : ∀ x y, len x = len y) :
    (Trials.compile (flexKeys G hh enc fill k A pad i)).Allows
      (fun p ↦ p.count ≤ count m q h+1) ∧
    (Trials.compile (flexCipher G hh enc fill k A pad i)).Allows
      (fun p ↦ p.count ≤ count m q h ∧ p.EqualLength len) := by
  refine ⟨Trials.allows _ (fun _ _ _ _ ↦ le_rfl), Trials.allows _ ?_⟩
  intro r a b l
  let D := flexAt G hh enc fill k A pad i r a b
  exact ⟨le_rfl, Boundary.Source.legal _ l (D.se l) (D.legal l len (fun _ ↦ fixed _ _))⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem flex_average :
    G.flexSum hh fill k A pad i enc S =
      2 * ((L * (i.val+1) : Nat) : ℝ) * h *
      (diff ((Trials.compile (flexKeys G hh enc fill k A pad i)).prob
        (Batch.hkr (Flex.tapes (Plain.supply S n m q h) n h (count m q h)))) +
       diff ((Trials.compile (flexCipher G hh enc fill k A pad i)).prob
        (Batch.cpa (Flex.tapes (Plain.supply S n m q h) n h (count m q h))))) :=
  Trials.pair (flexKeys G hh enc fill k A pad i) (Batch.hkr (Flex.tapes (Plain.supply S n m q h) n h (count m q h)))
    (flexCipher G hh enc fill k A pad i) (Batch.cpa (Flex.tapes (Plain.supply S n m q h) n h (count m q h)))

end FlexTests

section RawTests

variable (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (pad : Bits n) (i : Slot q)

def rawAt (r : Fin L) (a : Fin (i.val+1)) (b : Bool) :=
  rawCell (G.profile r) (judge G.part k i r) hh e fill k A pad i (Fin.castLE i.isLt a) b

def rawKeys : Trials L (i.val+1) h (Batch.HKR P (RawTape P n m q h)) :=
  fun r a b l ↦
    let D := rawAt G hh e fill k A pad i r a b
    (rowSource (G.profile r) (Fin.castLE i.isLt a)).hk l (D.nike l)

def rawCipher : Trials L (i.val+1) h (Batch.CPA P (RawTape P n m q h)) :=
  fun r a b l ↦
    let D := rawAt G hh e fill k A pad i r a b
    (rowSource (G.profile r) (Fin.castLE i.isLt a)).se l (D.se l)

def rawOutput : Trials L (i.val+1) h (Wave.PublicProgram P n (RootTape P n m q h)) :=
  fun r a b l ↦
    let D := rawAt G hh e fill k A pad i r a b
    (rowSource (G.profile r) (Fin.castLE i.isLt a)).output D l

theorem raw_allows (len : P.SK → Nat) (fixed : ∀ x y, len x = len y) :
    (Trials.compile (rawKeys G hh e fill k A pad i)).Allows
      (fun p ↦ p.count ≤ count m q h) ∧
    (Trials.compile (rawCipher G hh e fill k A pad i)).Allows
      (fun p ↦ p.count ≤ count m q h ∧ p.EqualLength len) := by
  refine ⟨Trials.allows _ (fun _ _ _ _ ↦ le_rfl), Trials.allows _ ?_⟩
  intro r a b l
  let D := rawAt G hh e fill k A pad i r a b
  exact ⟨le_rfl, Boundary.Source.legal _ l (D.se l) (D.legal l len (fun _ ↦ fixed _ _))⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem raw_average :
    G.rawSum hh e fill k A pad i S =
      2 * ((L * (i.val+1) : Nat) : ℝ) * h *
      (diff ((Trials.compile (rawKeys G hh e fill k A pad i)).prob
        (Batch.hkr (Raw.tapes (Plain.supply S n m q h) n h (count m q h)))) +
       diff ((Trials.compile (rawCipher G hh e fill k A pad i)).prob
        (Batch.cpa (Raw.tapes (Plain.supply S n m q h) n h (count m q h)))) +
       diff ((Trials.compile (rawOutput G hh e fill k A pad i)).prob
        (Wave.outputGame S.root e (Raw.side (Plain.supply S n m q h) n h (count m q h))))) :=
  Trials.triple (rawKeys G hh e fill k A pad i) (Batch.hkr (Raw.tapes (Plain.supply S n m q h) n h (count m q h)))
    (rawCipher G hh e fill k A pad i) (Batch.cpa (Raw.tapes (Plain.supply S n m q h) n h (count m q h)))
    (rawOutput G hh e fill k A pad i)
    (Wave.outputGame S.root e (Raw.side (Plain.supply S n m q h) n h (count m q h)))

end RawTests

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
