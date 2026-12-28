module

public import Proofs.BeeKEM.Security.CommonAdaptiveFamily
public import Proofs.BeeKEM.Security.CommonCostAdaptivePicker
public import Proofs.BeeKEM.Security.CommonCostRouteEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter

open Route.Meter (Designs Implement Bounded Choose ChooseTag RawReady FlexReady)

abbrev Engines (P : Nat → Suite) (X : Nat → Type) (m q h : Nat → Nat) (I σ : Nat → Type) :=
  ∀ z : Nat, Nat → Controller (P z) (m z) (q z) (h z) (I z) (X z) (σ z)

abbrev Raw (P : Nat → Suite) (X : Nat → Type) (m q h : Nat → Nat) (σ : Nat → Type) :=
  Engines P X m q h (fun _ ↦ Unit) σ

abbrev Flex (P : Nat → Suite) (X : Nat → Type) (m q h : Nat → Nat) (σ : Nat → Type) :=
  Engines P X m q h (fun z ↦ Tags (P z) (q z)) σ

variable {P : Nat → Suite} {X I σ : Nat → Type} {m q h L M : Nat → Nat}
    {J : Designs X m q L M} (V : Implement J) (d : Nat → Nat)
    (C : Raw P X m q h σ) (T : Flex P X m q h σ)

def tuples : Tuples P X m q h := fun z k ↦ (C z k).tree (d z) ()

def trees : Policies P X m q h := fun z k ↦ (T z k).tree (d z)

def programs : Implement (spread J) :=
  fun z k ↦ extra (V z k)

def rawCode : Choose (rawPick J (tuples d C)) :=
  fun z k ↦ raw (V z k) (d z) (C z k)

def flexCode : ChooseTag (flexPick J (trees d T)) :=
  fun z k ↦ flex (V z k) (d z) (T z k)

structure Budget (E : Engines P X m q h I σ) : Prop where
  choices : PolyBound L
  depth : PolyBound d
  build : ∃ p, PolyBound p ∧ Bounded V p
  single : ∃ u, PolyBound u ∧ ∀ z k, 1 ≤ k → (E z k).Within (u z)

theorem programs_bounded {p : Nat → Nat} (jobs : Bounded V p) :
    Bounded (programs V) (fun z ↦ p z + 3) :=
  fun z k hk ↦ extra_within (V z k) (jobs z k hk)

variable {V d C T}

theorem raw_ready (ph : PolyBound h) (ok : Budget V d C) :
    RawReady (programs V) (rawCode V d C) := by
  obtain ⟨p,pp,jobs⟩ := ok.build
  obtain ⟨u,pu,single⟩ := ok.single
  exact ⟨ok.choices.clog_two,
    ⟨_,pp.add (PolyBound.const 3),programs_bounded V jobs⟩,
    ⟨_,certify_poly ph ok.choices ok.depth pu pp,
      fun z k hk r ↦ raw_within (V z k) (d z) (C z k) r (jobs z k hk) (single z k hk)⟩⟩

theorem flex_ready (pq : PolyBound q) (ph : PolyBound h) (ok : Budget V d T) :
    FlexReady (programs V) (flexCode V d T) := by
  obtain ⟨p,pp,jobs⟩ := ok.build
  obtain ⟨u,pu,single⟩ := ok.single
  exact ⟨ok.choices.clog_two,
    ⟨_,pp.add (PolyBound.const 3),programs_bounded V jobs⟩,
    ⟨_,flex_poly pq ph ok.choices ok.depth pu pp,
      fun z k hk r ↦ flex_within (V z k) (d z) (T z k) r (jobs z k hk) (single z k hk)⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter
