module

public import Proofs.BeeKEM.Security.PhaseCostPlayer
public import Proofs.BeeKEM.Security.LotteryCostPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open IdealSecret Wide
open Wide.Select.Meter.Actor (Original DerivedCode originals tagged RawPrice FlexPrice)
open Wide.Select.Lottery (RawPolicy FlexPolicy)

abbrev States (P : Nat → Suite) (m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ State (User (m z)) (P z) (σ z)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q lo u : Nat → Nat}
    (k hi : Nat → Nat) (p : ∀ z, Fin (lo z) → Bits (bits z))
    (A : Original P bits m σ) (B : DerivedCode P bits m q σ)

def raw : Original P bits m (States P m σ) := fun z ↦ wrap (k z) (hi z) (p z) (A z)

def exported : DerivedCode P bits m q (States P m σ) := fun z tags ↦
  let a := B z tags
  ⟨wrap (k z) (hi z) (p z) a.value,a.steps+3⟩

theorem raw_value (q : Nat → Nat) :
    originals q (raw k hi p A) =
      fun z ↦ Phase.player (k z) (hi z) (p z) (originals q A z) :=
  funext fun z ↦ player _ _ _ (A z) _

theorem flex_value :
    tagged (exported k hi p B) =
      fun z t ↦ Phase.player (k z) (hi z) (p z) (tagged B z t) :=
  funext fun z ↦ funext fun t ↦ player _ _ _ (B z t).value _

def work (q u : Nat → Nat) := fun z ↦ price (q z + 1) (u z) 9

theorem work_poly (pq : PolyBound q) (pu : PolyBound u) : PolyBound (work q u) :=
  price_poly (pq.add (PolyBound.const 1)) pu (PolyBound.const 9)

theorem raw_price (cheap : RawPrice q u A) : RawPrice q (work q u) (raw k hi p A) :=
  fun z ↦ within _ _ _ (A z) (cheap z)

theorem flex_price (cheap : FlexPrice u B) : FlexPrice (work q u) (exported k hi p B) := by
  intro z t
  obtain ⟨first,next⟩ := cheap z t
  refine ⟨?_,within _ _ _ (B z t).value next⟩
  change (B z t).steps+3 ≤ price _ (u z) 9
  unfold price
  omega

theorem raw_allowed {Y : RawPolicy P bits m (States P m σ)}
    (pq : PolyBound q) (pu : PolyBound u) (cheap : RawPrice q u A)
    (permit : Y.player (raw k hi p A)) :
    RawPolicy.Allowed Y q (raw k hi p A) :=
  ⟨permit,_,work_poly pq pu,raw_price k hi p A cheap⟩

theorem flex_allowed {Y : FlexPolicy P bits m q (States P m σ)}
    (pq : PolyBound q) (pu : PolyBound u) (cheap : FlexPrice u B)
    (permit : Y.player (exported k hi p B)) :
    FlexPolicy.Allowed Y (exported k hi p B) :=
  ⟨permit,_,work_poly pq pu,flex_price k hi p B cheap⟩

end Proofs.BeeKEM.Security.Live.Phase.Meter
