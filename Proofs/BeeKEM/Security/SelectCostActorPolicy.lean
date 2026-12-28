module

public import Proofs.BeeKEM.Security.SelectCostActorLayout
public import Proofs.BeeKEM.Security.OracleOneKeyCostFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open IdealSecret

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

def Layout.menu : Layout m q L → Menus m q L
  | .required C | .residual C => C

structure RawPolicy (P : Nat → Suite) (bits m q h L : Nat → Nat) (σ : Nat → Type) where
  unit : Nat → Nat
  poly : PolyBound unit
  base : (∀ z, (P z).SK ↪ Bits (bits z)) → (∀ z, (P z).SK) → (∀ z, Bits (bits z)) → Prop
  menu : Menus m q L → Prop
  player : Original P bits m σ → Prop

structure FlexPolicy (P : Nat → Suite) (bits m q h L : Nat → Nat) (σ : Nat → Type) where
  unit : Nat → Nat
  poly : PolyBound unit
  base : (∀ z, (P z).DK → Bits (bits z)) → (∀ z, (P z).SK) → (∀ z, Bits (bits z)) → Prop
  menu : Menus m q L → Prop
  player : DerivedCode P bits m q σ → Prop

variable (S : Layout m q L) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

namespace RawPolicy

variable (X : RawPolicy P bits m q h L σ)

def Allowed (A : Original P bits m σ) : Prop :=
  X.player A ∧ ∃ p, PolyBound p ∧ RawPrice q p A

inductive Certificate : RawGroups.Certificate P (Plain.Tapes P bits m q h) bits h
    (sizes m q h) (budget q) L where
  | build (S : Layout m q L) (hh : ∀ z, 0 < h z)
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
      (A : Original P bits m σ) (pad : ∀ z, Bits (bits z))
      (base : X.base e fill pad) (menus : X.menu S.menu) (actor : X.Allowed A) :
      Certificate (S.raw hh e fill A pad) (S.rawDevices hh e fill A pad)

abbrev Keys := RawGroups.OneAllowed X.Certificate X.unit
abbrev Cipher := RawGroups.SingleAllowed X.Certificate X.unit
abbrev Output := RawGroups.OutAllowed X.Certificate X.unit

theorem covers : RawGroups.OneCovers X.Certificate X.unit X.Keys X.Cipher X.Output :=
  RawGroups.one_covers _ _

theorem permitted (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (base : X.base e fill pad) (menus : X.menu S.menu) (actor : X.Allowed A) :
    X.Keys (Oracle.OneKey.programs (RawGroups.left (S.raw hh e fill A pad)) (sizes m q h)) ∧
      X.Cipher (Oracle.Single.programs (RawGroups.right (S.raw hh e fill A pad)) (sizes m q h)) ∧
      X.Output (RawGroups.terminal (S.raw hh e fill A pad)) := by
  obtain ⟨p, pp, price⟩ := actor.2
  exact X.covers.permitted (V := S.rawDevices hh e fill A pad)
    (pq.add (PolyBound.const 1)) pl ph (sizes_poly pm pq ph) (S.cost_poly pm pq ph pl pp)
    X.poly (.build S hh e fill A pad base menus actor) (S.rawBounded hh e fill A pad price)

end RawPolicy

namespace FlexPolicy

variable (X : FlexPolicy P bits m q h L σ)

def Allowed (B : DerivedCode P bits m q σ) : Prop :=
  X.player B ∧ ∃ p, PolyBound p ∧ FlexPrice p B

inductive Certificate : Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h
    (sizes m q h) (groupedCount (budget q) L) where
  | build (S : Layout m q L) (hh : ∀ z, 0 < h z)
      (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
      (B : DerivedCode P bits m q σ) (pad : ∀ z, Bits (bits z))
      (base : X.base enc fill pad) (menus : X.menu S.menu) (actor : X.Allowed B) :
      Certificate (FlexGroups.flatten (S.flex hh enc fill B pad))
        (FlexGroups.install (S.flexDevices hh enc fill B pad))

abbrev Keys := FlexGroups.OneAllowed X.Certificate X.unit
abbrev Cipher := FlexGroups.SingleAllowed X.Certificate X.unit

theorem covers : FlexGroups.OneCovers X.Certificate X.unit X.Keys X.Cipher :=
  FlexGroups.one_covers _ _

theorem permitted (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (base : X.base enc fill pad) (menus : X.menu S.menu) (actor : X.Allowed B) :
    X.Keys (Oracle.OneKey.programs (FlexGroups.left (S.flex hh enc fill B pad))
      (fun z ↦ sizes m q h z+1)) ∧
      X.Cipher (Oracle.Single.programs (FlexGroups.right (S.flex hh enc fill B pad)) (sizes m q h)) := by
  obtain ⟨p, pp, price⟩ := actor.2
  exact X.covers.permitted (V := S.flexDevices hh enc fill B pad)
    (pq.add (PolyBound.const 1)) pl ph (sizes_poly pm pq ph) (S.cost_poly pm pq ph pl pp)
    X.poly (.build S hh enc fill B pad base menus actor) (S.flexBounded hh enc fill B pad price)

end FlexPolicy
end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
