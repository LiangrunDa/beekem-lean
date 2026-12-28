module

public import Proofs.BeeKEM.Security.SelectCostActorEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open IdealSecret

abbrev Original (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  ∀ z, Code (P z) (m z) (bits z) (σ z)

abbrev DerivedCode (P : Nat → Suite) (bits m q : Nat → Nat) (σ : Nat → Type) :=
  ∀ z, Tagged (P z) (m z) (bits z) (q z) (σ z)

variable {P : Nat → Suite} {bits m q h L p : Nat → Nat} {σ : Nat → Type}

def originals (q : Nat → Nat) (A : Original P bits m σ) : Actors P bits m :=
  fun z ↦ (A z).player (q z+1)

def tagged (B : DerivedCode P bits m q σ) : Derived.Actors P bits m q :=
  fun z ↦ select (B z)

theorem originals_limit (q : Nat → Nat) (A : Original P bits m σ) :
    ∀ z, Game.QueryBound (originals q A z) (q z+1) :=
  fun z ↦ (A z).queryBound _

theorem tagged_limit (B : DerivedCode P bits m q σ) :
    ∀ z t, Game.QueryBound (tagged B z t) (q z+1) :=
  fun z ↦ select_queries (B z)

def RawPrice (q p : Nat → Nat) (A : Original P bits m σ) : Prop :=
  ∀ z, (A z).Within (q z+1) (p z)

def FlexPrice (p : Nat → Nat) (B : DerivedCode P bits m q σ) : Prop :=
  ∀ z, Fits (B z) (p z)

inductive Layout (m q L : Nat → Nat) where
  | required (menu : Menus m q L)
  | residual (menu : Menus m q L)

namespace Layout

def width : Layout m q L → Nat → Nat
  | .required _ => L
  | .residual _ => fun z ↦ L z+1

def plans : (S : Layout m q L) → Strategies m q S.width
  | .required C => requiredPlans C
  | .residual C => residualPlans C

def tests : (S : Layout m q L) → Classifiers S.plans
  | .required C => requiredClassifiers C
  | .residual C => residualClassifiers C

def index : (S : Layout m q L) → ∀ z, Fin (L z) → Fin (S.width z)
  | .required _, _ => id
  | .residual _, _ => Fin.succ

def price : Layout m q L → Nat → Nat
  | .required _ => requiredBound m q L
  | .residual _ => residualBound m q L

variable (S : Layout m q L)

theorem tests_bound : Bounded S.tests S.price := by
  cases S with
  | required C => exact required_bounded C
  | residual C => exact residual_bounded C

theorem price_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound S.price := by
  cases S with
  | required => exact required_poly pm pq pl
  | residual => exact residual_poly pm pq pl

def cost (h p : Nat → Nat) := fun z ↦ work m q h S.price z + extra (q z) (p z) + 1

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pl : PolyBound L) (pp : PolyBound p) : PolyBound (S.cost h p) :=
  ((work_poly pm pq ph (S.price_poly pm pq pl)).add (extra_poly pq pp)).add (PolyBound.const 1)

variable (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (A : Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

def raw : RawGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L :=
  fun z k i r ↦ rawCells (S.plans z k) (hh z) (e z) (fill z) k (originals q A z) (pad z)
    i (S.index z r)

def flex : FlexGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L :=
  fun z k i r ↦ flexCells (S.plans z k) (hh z) (enc z) (fill z) k (tagged B z) (pad z)
    i (S.index z r)

def rawDevices : RawGroups.Devices (S.raw hh e fill A pad) :=
  fun z k i r j b ↦ {
    run := fun pool w vs d ↦
      (perform (S.plans z k) (S.tests z k) (hh z) (plain (e z)) (fill z) k (fixed (q z) (A z))
        (pad z) i (S.index z r) j b pool w (Derived.tags w.1.1.1 j) vs d).map id
    correct := fun pool w vs d ↦
      (perform_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
        (runRaw_value _ _ _ _ _ _ _ _ _ _ _ _ pool w vs d) }

def flexDevices : FlexGroups.Devices (S.flex hh enc fill B pad) :=
  fun z k i r j b ↦ {
    run := fun pool w aux vs d ↦
      (perform (S.plans z k) (S.tests z k) (hh z) (derived (enc z)) (fill z) k (B z)
        (pad z) i (S.index z r) j b pool w aux vs (enc z ∘ d)).map id
    correct := fun pool w aux vs d ↦
      (perform_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
        (runFlex_value _ _ _ _ _ _ _ _ _ _ _ _ pool w aux vs d) }

theorem rawBounded (priceA : RawPrice q p A) :
    RawGroups.Bounded (S.rawDevices hh e fill A pad) (S.cost h p) :=
  fun z k pos i r j b pool w vs d ↦ Nat.add_le_add_right
    (perform_steps _ _ _ _ _ k _ _ i (S.index z r) j b pool w _ vs d (fixed_fits (priceA z))
      (S.tests_bound z k pos)) 1

theorem flexBounded (priceB : FlexPrice p B) :
    FlexGroups.Bounded (S.flexDevices hh enc fill B pad) (S.cost h p) :=
  fun z k pos i r j b pool w aux vs d ↦ Nat.add_le_add_right
    (perform_steps _ _ _ _ _ k _ _ i (S.index z r) j b pool w aux vs (enc z ∘ d) (priceB z)
      (S.tests_bound z k pos)) 1

end Layout
end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
