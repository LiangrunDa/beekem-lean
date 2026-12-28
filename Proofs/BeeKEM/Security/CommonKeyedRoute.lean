module

public import Proofs.BeeKEM.Security.CommonKeyedTests
public import Proofs.BeeKEM.Security.CommonKeyedStep
public import Proofs.BeeKEM.Security.CommonRouteCensusFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

namespace Policy

variable (D : Policy P m q h B) (F : Family P m q h B) (k : Nat)

def plainDesign : Table P m q h → Design m q k (Size m q B) 1 := fun T ↦ D.design T k

def tagDesign : PublicData P m q h → Design m q k (Size m q B) 1 :=
  fun x ↦ (F x.1).design x.2 k

theorem plain_uniform : Route.Uniform publicTable (D.plainDesign k) :=
  fun _ _ _ ↦ Iff.rfl

theorem tag_uniform : Route.Uniform publicData (tagDesign F k) :=
  fun _ _ _ ↦ Iff.rfl

def Reads (A : Derived.Tagged P n m q) : Prop :=
  ∀ t, Public.Reads (fun u c ↦ (F t).use u c = true) (A t)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

theorem raw_audit {A : Player P n m} (reads : Public.Reads (fun u c ↦ D.use u c = true) A) :
    Route.Census.Audit publicTable (D.plainDesign k) (Mass.any m) S (fun _ ↦ A) where
  permits := Mass.admits_any
  count T := (D.strong T k Mass.admits_any).count
  paths := ae_of_all _ fun x ↦ ⟨_,D.strong (table x) k Mass.admits_any,reads⟩

theorem flex_audit {A : Derived.Tagged P n m q} (reads : Reads F A) :
    Route.Census.Audit publicData (tagDesign F k) (Mass.any m) S A where
  permits := Mass.admits_any
  count x := ((F x.1).strong x.2 k Mass.admits_any).count
  paths := ae_of_all _ fun x ↦
    ⟨_,(F (Derived.tags x)).strong (table x) k Mass.admits_any,reads (Derived.tags x)⟩

end Policy

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
