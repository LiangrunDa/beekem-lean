module

public import Proofs.BeeKEM.Security.CommonRouteBase

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (F : X → Component m q)

section Original

variable (pick : RawPick P m q h X) (hh : 0 < h) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Player P n m) (pad : Bits n) (j : Slot q) (b : Bool)

def rawCells : Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    encode := e
    fill := fill
    observe := fun pool w vs d ↦
      let G := F (pick j pool w.1.1.1)
      if G.mask.row j then observe G hh (plain e) fill k pad j b pool w A vs d else false }

theorem aligned : (rawCells F pick hh e fill k A pad j b).Aligned := by
  intro l pool w vs us a d foc before except
  let G := F (pick j pool w.1.1.1)
  have eq := Common.aligned G hh e fill k A pad j b l pool w vs us a d foc before except
  by_cases active : G.mask.row j = true
  · unfold G at active
    simpa only [rawCells, Common.rawCells, G, active, ↓reduceIte] using eq
  · unfold G at active
    simp [rawCells, active]

def rawPick (j : Slot q) (w : Plain.Trial P n m q h) : X :=
  pick j w.1.2 w.1.1.1.2.1.1.1

theorem raw_run (K : Keys P) (w : Plain.Trial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    let G := F (rawPick pick j w)
    (rawCells F pick hh e fill k A pad j b).run c w =
      if G.mask.row j then
        full G hh (plain e) fill k (fun _ ↦ A) pad s b (refreshRaw (scene G.mask K j) j w)
      else false := by
  intro G
  have step := Common.raw_run G hh e fill k A pad j b K w s c range now
  by_cases live : G.mask.row j = true
  · unfold G rawPick at live
    simpa only [Raw.Delivery.run, Common.rawCells, rawCells, G, rawPick, live, ↓reduceIte] using step
  · unfold G rawPick at live
    simp only [Raw.Delivery.run, rawCells, G, rawPick, live, Bool.false_eq_true, ↓reduceIte]

end Original

section DerivedOutput

variable (pick : FlexPick P m q h X) (hh : 0 < h) (enc : P.DK → Bits n)
    (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (pad : Bits n) (j : Slot q) (b : Bool)

def flexCells : Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    fill := fill
    observe := fun pool w aux vs d ↦
      let G := F (pick j pool w.1.1.1 aux)
      if G.mask.row j then observe G hh (derived enc) fill k pad j b pool w
        (A (Function.update (Derived.tags w.1.1.1) j aux)) vs (enc ∘ d) else false }

def flexPick (j : Slot q) (w : FlexTrial P n m q h) : X :=
  pick j w.1.2 w.1.1.1.2.1.1.1 w.1.1.1.1.1.1

theorem flex_run (K : Keys P) (w : FlexTrial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    let G := F (flexPick pick j w)
    (flexCells F pick hh enc fill k A pad j b).run c w =
      if G.mask.row j then
        full G hh (derived enc) fill k A pad s b (refreshFlex enc (scene G.mask K j) j w)
      else false := by
  intro G
  have step := Common.flex_run G hh enc fill k A pad j b K w s c range now
  by_cases live : G.mask.row j = true
  · unfold G flexPick at live
    simpa only [Flex.Delivery.run, Common.flexCells, flexCells, G, flexPick, live, ↓reduceIte] using step
  · unfold G flexPick at live
    simp only [Flex.Delivery.run, flexCells, G, flexPick, live, Bool.false_eq_true, ↓reduceIte]

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
