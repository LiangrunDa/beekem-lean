module

public import Proofs.BeeKEM.Security.CommonRouteRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

abbrev KeyRow (P : Suite) (h : Nat) := Fin h → P.PK
abbrev Original (P : Suite) (m q h : Nat) (X : Type) :=
  KeyRow P h → RawPick P m q h X
abbrev Tagged (P : Suite) (m q h : Nat) (X : Type) :=
  KeyRow P h → FlexPick P m q h X

def keys (w : Sample P n m q h) : KeyRow P h := fun l ↦ (w.1.2 l).1.1

def exposedKeys (vs : Fin h → Version P) : KeyRow P h := fun l ↦ (vs l).focus

theorem read_keys (w : Sample P n m q h) (fill : P.SK) (c : Nat) :
    exposedKeys (given fill w c) = keys w := funext (focus_given w fill c)

variable (R : Branch P m q h X) (F : X → Component m q)

def RawReady (K : Keys P) (pick : Original P m q h X) : Prop :=
  ∀ i j, (F i).mask.row j = true → ∀ {n} (w : Sample P n m q h),
    pick (keys w) j w.2 w.1.1.2.1.1 = i ↔ R (world (F i).mask K j w) = i

def FlexReady (K : Keys P) (pick : Tagged P m q h X) : Prop :=
  ∀ i j, (F i).mask.row j = true → ∀ {n} (w : Sample P n m q h),
    pick (keys w) j w.2 w.1.1.2.1.1 w.1.1.1.1.1 = i ↔ R (world (F i).mask K j w) = i

section PlainKeys

variable (pick : Original P m q h X) (hh : 0 < h) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Player P n m) (pad : Bits n) (j : Slot q) (b : Bool)

def rawCells : Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    encode := e
    fill := fill
    observe := fun pool w vs d ↦
      (Route.rawCells F (pick (exposedKeys vs)) hh e fill k A pad j b).observe pool w vs d }

theorem aligned : (rawCells F pick hh e fill k A pad j b).Aligned := by
  intro l pool w vs us a d foc before except
  have eq := Route.aligned F (pick (exposedKeys vs)) hh e fill k A pad j b
    l pool w vs us a d foc before except
  have same : exposedKeys vs = exposedKeys us := funext foc
  simp only [rawCells, ← same]
  exact eq

def rawPick (j : Slot q) (w : Plain.Trial P n m q h) : X :=
  Route.rawPick (pick (keys (Plain.strip w))) j w

theorem raw_run (K : Keys P) (w : Plain.Trial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    let G := F (rawPick pick j w)
    (rawCells F pick hh e fill k A pad j b).run c w =
      if G.mask.row j then
        full G hh (plain e) fill k (fun _ ↦ A) pad s b (refreshRaw (scene G.mask K j) j w)
      else false := by
  intro G
  refine Eq.trans ?_ (Route.raw_run F (pick (keys (Plain.strip w))) hh e fill k A pad j b
    K w s c range now)
  rw [← read_keys (Plain.strip w) fill c]
  rfl

end PlainKeys

section DerivedKeys

variable (pick : Tagged P m q h X) (hh : 0 < h) (enc : P.DK → Bits n)
    (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (pad : Bits n) (j : Slot q) (b : Bool)

def flexCells : Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    fill := fill
    observe := fun pool w aux vs d ↦
      (Route.flexCells F (pick (exposedKeys vs)) hh enc fill k A pad j b).observe pool w aux vs d }

def flexPick (j : Slot q) (w : FlexTrial P n m q h) : X :=
  Route.flexPick (pick (keys (stripFlex w))) j w

theorem flex_run (K : Keys P) (w : FlexTrial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    let G := F (flexPick pick j w)
    (flexCells F pick hh enc fill k A pad j b).run c w =
      if G.mask.row j then
        full G hh (derived enc) fill k A pad s b (refreshFlex enc (scene G.mask K j) j w)
      else false := by
  intro G
  refine Eq.trans ?_ (Route.flex_run F (pick (keys (stripFlex w))) hh enc fill k A pad j b
    K w s c range now)
  rw [← read_keys (stripFlex w) fill c]
  rfl

end DerivedKeys

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
