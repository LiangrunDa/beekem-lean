module

public import Proofs.BeeKEM.Security.LotteryCostRetryMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open IdealSecret
open Cost (Tick)
open Meter.Actor (Tagged select extra perform perform_value perform_steps
  DerivedCode originals tagged RawPrice FlexPrice fixed fixed_fits)
open Select.Meter (runRaw_value runFlex_value work_poly)

namespace Program

variable {P : Suite} {σ : Type} {n m q k h L t p u : Nat}
    {J : Menus m q t L} (V : Program J) (i : Slot q) (r : Fin (t*L)) (k : Nat)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (A : Tagged P m n q σ) (pad : Bits n)
    (j : Slot q) (b : Bool) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → Bits n)

def replay : Tick Bool :=
  let z := finProdFinEquiv.symm r
  let menu := V.fetch z.1
  let out := perform (selected menu.value k) (classifier menu.value k) hh g fill k A pad
    i z.2.succ j b pool w aux vs d
  ⟨out.value, menu.steps + out.steps + 6⟩

theorem replay_value :
    (V.replay i r k hh g fill A pad j b pool w aux vs d).value =
      (Meter.perform (plan J k r) (classifier (J (finProdFinEquiv.symm r).1) k)
        hh g fill k (select A) pad i (place r) j b pool w aux vs d).value := by
  simp only [replay, perform_value]
  rw [V.correct]
  rfl

def bound (m q h L p u : Nat) :=
  p + (Meter.bound q h (Wide.count m q h) (groupBound m q L) + extra q u) + 6

theorem replay_steps (fee : V.Within p) (price : Meter.Actor.Fits A u) :
    (V.replay i r k hh g fill A pad j b pool w aux vs d).steps ≤ bound m q h L p u := by
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add (fee _)
  exact perform_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ price (classifier_within _ _)

end Program

variable {P : Nat → Suite} {bits m q h L t p u : Nat → Nat} {σ : Nat → Type}
    {J : Strategies m q t L}

abbrev Engine (J : Strategies m q t L) := ∀ z k, Program (J z k)

namespace Engine

variable (V : Engine J)

def Bounded (p : Nat → Nat) : Prop := ∀ z k, 1 ≤ k → (V z k).Within (p z)

abbrev cost (m q h L p u : Nat → Nat) :=
  fun z ↦ Program.bound (m z) (q z) (h z) (L z) (p z) (u z)

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pl : PolyBound L) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (cost m q h L p u) :=
  let scan := work_poly pm pq ph (group_poly pm pq pl)
  (pp.add (scan.add (Meter.Actor.extra_poly pq pu))).add (PolyBound.const 6)

variable (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (A : Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

def rawDevices : RawGroups.Devices (rawPlans J hh e fill (originals q A) pad) :=
  fun z k i r j b ↦ {
    run := fun pool w vs d ↦
      (V z k).replay i r k (hh z) (plain (e z)) (fill z) (fixed (q z) (A z)) (pad z)
        j b pool w (Derived.tags w.1.1.1 j) vs d
    correct := fun pool w vs d ↦
      ((V z k).replay_value i r k (hh z) (plain (e z)) (fill z) (fixed (q z) (A z)) (pad z)
        j b pool w (Derived.tags w.1.1.1 j) vs d).trans
        (runRaw_value _ _ _ _ _ _ _ _ _ _ _ _ pool w vs d) }

def flexDevices : FlexGroups.Devices (flexPlans J hh enc fill (tagged B) pad) :=
  fun z k i r j b ↦ {
    run := fun pool w aux vs d ↦
      (V z k).replay i r k (hh z) (derived (enc z)) (fill z) (B z) (pad z)
        j b pool w aux vs (enc z ∘ d)
    correct := fun pool w aux vs d ↦
      ((V z k).replay_value i r k (hh z) (derived (enc z)) (fill z) (B z) (pad z)
        j b pool w aux vs (enc z ∘ d)).trans
        (runFlex_value _ _ _ _ _ _ _ _ _ _ _ _ pool w aux vs d) }

theorem raw_bounded (bound : Bounded V p) (price : RawPrice q u A) :
    RawGroups.Bounded (rawDevices V hh e fill A pad) (cost m q h L p u) :=
  fun z k pos i r j b pool w vs d ↦
    (V z k).replay_steps i r k (hh z) (plain (e z)) (fill z) (fixed (q z) (A z)) (pad z)
      j b pool w (Derived.tags w.1.1.1 j) vs d (bound z k pos) (fixed_fits (price z))

theorem flex_bounded (bound : Bounded V p) (price : FlexPrice u B) :
    FlexGroups.Bounded (flexDevices V hh enc fill B pad) (cost m q h L p u) :=
  fun z k pos i r j b pool w aux vs d ↦
    (V z k).replay_steps i r k (hh z) (derived (enc z)) (fill z) (B z) (pad z)
      j b pool w aux vs (enc z ∘ d) (bound z k pos) (price z)

end Engine
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
