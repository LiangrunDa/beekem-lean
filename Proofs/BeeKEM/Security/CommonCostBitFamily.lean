module

public import Proofs.BeeKEM.Security.CommonCostBitActor
public import Proofs.BeeKEM.Security.LotteryCostPolicy
public import Proofs.BeeKEM.Security.LotteryCostSelector

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor.BitReader

open Cost (Tick)

abbrev Readers (bits m : Nat → Nat) (σ τ : Nat → Type) :=
  ∀ z, BitReader (User (m z)) (bits z) (σ z) (τ z)

abbrev TaggedReaders (P : Nat → Suite) (bits m q : Nat → Nat) (σ τ : Nat → Type) :=
  ∀ z, (Slot (q z) → (P z).PK) → Tick (BitReader (User (m z)) (bits z) (σ z) (τ z))

abbrev State (σ : Nat → Type) := fun z ↦ Nat × σ z

variable {P : Nat → Suite} {σ τ : Nat → Type} {bits m q p v : Nat → Nat}
    (d : Nat → Nat) (V : Readers bits m σ τ) (T : TaggedReaders P bits m q σ τ)
    (A : Original P bits m σ) (B : DerivedCode P bits m q σ)

def raw : Original P bits m (State σ) := fun z ↦ (V z).proxy (A z) (d z)

def exported : DerivedCode P bits m q (State σ) := fun z tags ↦
  let view := T z tags
  let code := B z tags
  ⟨view.value.proxy code.value (d z),view.steps+code.steps+4⟩

theorem raw_reads (q : Nat → Nat) (z : Nat) :
    Public.ReadsBits (originals q (raw d V A) z) (d z) :=
  (V z).reads (A z) _ _

theorem flex_reads (z : Nat) (tags : Slot (q z) → (P z).PK) :
    Public.ReadsBits (tagged (exported d T B) z tags) (d z) :=
  (T z tags).value.reads (B z tags).value _ _

def BasicCost (V : Readers bits m σ τ) (v : Nat → Nat) := ∀ z, (V z).Within (v z)

def TagCost (T : TaggedReaders P bits m q σ τ) (v : Nat → Nat) :=
  ∀ z tags, (T z tags).steps ≤ v z ∧ (T z tags).value.Within (v z)

def price (d v p : Nat → Nat) := fun z ↦ extraCost (d z) (v z) (p z)+v z+p z+4

theorem price_poly (pd : Cover.Logarithmic d) (pv : PolyBound v) (pp : PolyBound p) :
    PolyBound (price d v p) :=
  (((extra_poly (Lottery.Audit.poly_log pd) pv pp).add pv).add pp).add (PolyBound.const 4)

theorem raw_price (cheap : BasicCost V v) (active : RawPrice q p A) :
    RawPrice q (price d v p) (raw d V A) := by
  intro z
  have ok := (V z).within (A z) (cheap z) (active z) (d z)
  have le : extraCost (d z) (v z) (p z) ≤ price d v p z := by unfold price; omega
  exact ⟨fun y ↦ (ok.boot y).trans le,fun i s old room ↦ (ok.move i s old room).trans le,
    fun i s r old room ask y ↦ (ok.resume i s r old room ask y).trans le⟩

theorem flex_price (cheap : TagCost T v) (active : FlexPrice p B) :
    FlexPrice (price d v p) (exported d T B) := by
  intro z tags
  obtain ⟨left,view⟩ := cheap z tags
  obtain ⟨right,code⟩ := active z tags
  have ok := (T z tags).value.within (B z tags).value view code (d z)
  have le : extraCost (d z) (v z) (p z) ≤ price d v p z := by unfold price; omega
  refine ⟨?_,fun y ↦ (ok.boot y).trans le,fun i s old room ↦ (ok.move i s old room).trans le,
    fun i s r old room ask y ↦ (ok.resume i s r old room ask y).trans le⟩
  exact Nat.add_le_add_right (Nat.add_le_add (left.trans (Nat.le_add_left _ _)) right) 4

theorem raw_allowed {Y : Lottery.RawPolicy P bits m (State σ)} (pd : Cover.Logarithmic d)
    (pv : PolyBound v) (pp : PolyBound p) (cheap : BasicCost V v) (active : RawPrice q p A)
    (permit : Y.player (raw d V A)) : Lottery.RawPolicy.Allowed Y q (raw d V A) :=
  ⟨permit,_,price_poly d pd pv pp,raw_price d V A cheap active⟩

theorem flex_allowed {Y : Lottery.FlexPolicy P bits m q (State σ)} (pd : Cover.Logarithmic d)
    (pv : PolyBound v) (pp : PolyBound p) (cheap : TagCost T v) (active : FlexPrice p B)
    (permit : Y.player (exported d T B)) : Lottery.FlexPolicy.Allowed Y (exported d T B) :=
  ⟨permit,_,price_poly d pd pv pp,flex_price d T B cheap active⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor.BitReader
