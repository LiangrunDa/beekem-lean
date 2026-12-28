module

public import Proofs.BeeKEM.Security.CommonVisibleCatalog
public import Proofs.BeeKEM.Security.CommonVisibleFamily
public import Proofs.BeeKEM.Security.GrowthScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

abbrev PlainCatalogs (P : Nat → Suite) (m q h L : Nat → Nat) :=
  ∀ z : Nat, Nat → Catalog (P z) (m z) (q z) (h z) (L z)

abbrev TagCatalogs (P : Nat → Suite) (m q h L : Nat → Nat) :=
  ∀ z : Nat, Nat → Tags (P z) (q z) → Catalog (P z) (m z) (q z) (h z) (L z)

abbrev Tables (P : Nat → Suite) (m q h : Nat → Nat) (z : Nat) :=
  Table (P z) (m z) (q z) (h z)

abbrev PublicData (P : Nat → Suite) (m q h : Nat → Nat) (z : Nat) :=
  Tags (P z) (q z) × Tables P m q h z

def rawRoutes : Routes P (Tables P m q h) m q h :=
  fun _ _ ↦ fromTable id

def flexRoutes : Routes P (PublicData P m q h) m q h :=
  fun _ _ ↦ withTags Prod.mk

variable (C : PlainCatalogs P m q h L) (D : TagCatalogs P m q h L)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))

def branches : Meter.Designs (Tables P m q h) m q L (fun _ ↦ 1) :=
  fun z k ↦ (C z k).original k

def variants : Meter.Designs (PublicData P m q h) m q L (fun _ ↦ 1) :=
  fun z k ↦ Catalog.exported (D z k) k

def pickRaw : Originals P (Tables P m q h) m q h L :=
  fun z k ↦ rawChoices (branches C z k) (Rule.rounds (m z) (q z)) id

def pickFlex : Variants P (PublicData P m q h) m q h L :=
  fun z k ↦ flexChoices (variants D z k) (Rule.rounds (m z) (q z)) Prod.mk

def rawTests (A : Actors P bits m) :=
  rawSeries (branches C) hh fill pad (pickRaw C) e A

def flexTests (A : Derived.Actors P bits m q) :=
  flexSeries (variants D) hh fill pad (pickFlex D) enc A

variable (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q)

theorem raw_valid : Valid rawRoutes (branches C) S A :=
  fun z k _ ↦ ⟨raw_uniform _ _, Filter.Eventually.of_forall fun x ↦
    ⟨_, ((C z k).menu (table x)).sound k (all (m z)), Adaptive.Prefix.Auto.read_all _⟩⟩

theorem flex_valid : Valid flexRoutes (variants D) S A :=
  fun z k _ ↦ ⟨flex_uniform _ _, Filter.Eventually.of_forall fun x ↦
    ⟨_, ((D z k (Derived.tags x)).menu (table x)).sound k (all (m z)),
      Adaptive.Prefix.Auto.read_all _⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
