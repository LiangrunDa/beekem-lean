module

public import Proofs.BeeKEM.Security.CommonKeyedMass
public import Proofs.BeeKEM.Security.CommonVisibleChoice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

abbrev PublicData (P : Suite) (m q h : Nat) := (Slot q → P.PK) × Table P m q h

def publicTable (x : Draw P m q h) := table x

def publicData (x : Draw P m q h) : PublicData P m q h := (Derived.tags x,table x)

theorem read_eq (W : Mask m q) (K : Keys P) (j : Slot q) (w : Sample P n m q h) :
    read W (Route.Visible.keys w) j w.2 w.1.1.2.1.1 = table (world W K j w) := by
  funext a
  simp only [read,table,world,refresh,assign,parts]
  cases fromSlot W j a with
  | inl => rfl
  | inr y => cases y <;> rfl

theorem send_eq (W : Mask m q) (K : Keys P) (j : Slot q) (w : Sample P n m q h) :
    send W (Route.Visible.keys w) j w.2 w.1.1.2.1.1 w.1.1.1.1.1 = publicData (world W K j w) := by
  exact Prod.ext (tags_eq W K j w) (read_eq W K j w)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (W : Fin L → Mask m q) (k : Nat) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n)
    {K : Keys P} {S : Sources P Unit} (v : Two.Consistent S K)
    (j : Slot q) (b : Bool)

local notation "T" => Plain.supply S n m q h

include v

theorem raw_step (C : Fin L → Table P m q h → Component m q)
    (layout : ∀ r x, (C r x).mask = W r)
    {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active W (fun r _ ↦ C r) k hh (plain e) fill (fun _ ↦ A) pad)) :
    let p := fun r ↦ Route.rate publicTable (C r) hh (plain e) fill k (fun _ ↦ A) pad S
    let D := original W (fun r _ ↦ C r) k R hh fill pad e A
    ∑ r, (p r j.val b - p r (j.val+1) b) = ∑ i, ((D i j b).prob T 0 - (D i j b).prob T h) := by
  intro p D
  rw [Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin B)))]
  unfold D
  rw [raw_mass W k R hh fill pad S j b v C ok,raw_mass W k R hh fill pad S j b v C ok,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Route.Visible.raw_step _ _ _ _ _ _ j b (read (W r)) e A v ?_
  intro i l _ _ w
  rw [layout,read_eq]
  rfl

theorem flex_step (C : Panels P m q h L)
    (layout : ∀ r t x, (C r t x).mask = W r)
    {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (ok : Conforms R (active W C k hh (derived enc) fill A pad)) :
    let p := fun r ↦ Route.rate publicData (Function.uncurry (C r)) hh (derived enc) fill k A pad S
    let D := exported W C k R hh fill pad enc A
    ∑ r, (p r j.val b - p r (j.val+1) b) = ∑ i, ((D i j b).prob T 0 - (D i j b).prob T h) := by
  intro p D
  rw [Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin B)))]
  unfold D
  rw [flex_mass W k R hh fill pad S j b v C ok,flex_mass W k R hh fill pad S j b v C ok,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Route.Visible.flex_step _ _ _ _ _ _ j b (send (W r)) enc A v uniformKey ?_
  intro i l _ _ w
  rw [Function.uncurry_apply_pair,layout,send_eq]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
