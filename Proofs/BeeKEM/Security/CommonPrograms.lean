module

public import Proofs.BeeKEM.Security.CommonEngine
public import Proofs.BeeKEM.Security.SelectSupply
public import Proofs.BeeKEM.Security.SelectSeparate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

section RawCells

variable (F : Component m q) (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat)
    (A : Player P n m) (pad : Bits n) (j : Slot q) (b : Bool)

def rawCells : Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    encode := e
    fill := fill
    observe := fun pool w vs d ↦
      if F.mask.row j then observe F hh (plain e) fill k pad j b pool w A vs d
      else full F hh (plain e) fill k (fun _ ↦ A) pad j.val b w }

theorem aligned : (rawCells F hh e fill k A pad j b).Aligned := by
  intro l pool w vs us a d foc before except
  by_cases active : F.mask.row j = true
  · let M := F.mask
    let x := w.1.1.1
    let bk := book M x
    have sep := separated M hh fill j x pool (plain e) w.2 pad bk l foc before except
    let B := monitor M (rebuild M j x pool us) bk A
    have eq := sep.tree
      (ReadTree.cut (cut q b) (Position.extend w.1.1.2 pad)) k B
    simp only [rawCells, active, ↓reduceIte, observe]
    rw [rebuild_same M (j := j) x pool foc]
    exact Public.Layer.Paired.map eq (F.test)
  · simp [rawCells, active]

theorem raw_run (K : Keys P) (w : Plain.Trial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    (rawCells F hh e fill k A pad j b).run c w =
      full F hh (plain e) fill k (fun _ ↦ A) pad s b
        (if F.mask.row j then refreshRaw (scene F.mask K j) j w else w.1.1.1.2) := by
  cases active : F.mask.row j with
  | false =>
    simp only [Raw.Delivery.run, rawCells, active, Bool.false_eq_true, ↓reduceIte]
    exact idle_run F hh (plain e) fill k (fun _ ↦ A) pad j active b _ s range
  | true =>
    simp only [Raw.Delivery.run, rawCells, active, ↓reduceIte]
    exact active_run F hh (plain e) fill k (fun _ ↦ A) pad K j active b
      (Plain.strip w) w.1.1.1.2.2 w.2 s c range now

end RawCells

section FlexCells

variable (F : Component m q) (hh : 0 < h) (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (j : Slot q) (b : Bool)

def flexCells : Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    fill := fill
    observe := fun pool w aux vs d ↦
      if F.mask.row j then observe F hh (derived enc) fill k pad j b pool w
        (A (Function.update (Derived.tags w.1.1.1) j aux)) vs (enc ∘ d)
      else full F hh (derived enc) fill k A pad j.val b w }

theorem flex_run (K : Keys P) (w : FlexTrial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    (flexCells F hh enc fill k A pad j b).run c w =
      full F hh (derived enc) fill k A pad s b
        (if F.mask.row j then refreshFlex enc (scene F.mask K j) j w
         else w.1.1.1.2) := by
  cases active : F.mask.row j with
  | false =>
    simp only [Flex.Delivery.run, flexCells, active, Bool.false_eq_true, ↓reduceIte]
    exact idle_run F hh (derived enc) fill k A pad j active b _ s range
  | true =>
    simp only [Flex.Delivery.run, flexCells, active, ↓reduceIte]
    have change : (enc ∘ fun l : Fin h ↦ if l.val < c then w.2 l
        else P.share w.1.1.1.1.1.1 (w.1.1.2 l).1.2) =
        pick (derived enc) (stripFlex w) (enc ∘ w.2) c := by
      funext l
      simp only [Function.comp_apply, pick]
      split <;> rfl
    rw [change]
    exact active_run F hh (derived enc) fill k A pad K j active b
      (stripFlex w) w.1.1.1.2.2 (enc ∘ w.2) s c range now

end FlexCells

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
