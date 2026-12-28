module

public import Proofs.BeeKEM.Security.OracleRandomBitsCapStable
public import Proofs.BeeKEM.Security.PhaseCostRandomPermit

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.Meter (Generator Primitive)
open Batch.Path (Sources)

open Phase
open Phase.ByKey (Audit)
open Phase.Randomize.Meter (RawCert FlexCert RawPermit FlexPermit)
open Wide.Select.Meter (Actor)
open Lottery (RawPolicy FlexPolicy)

variable {P : Nat → Suite} {bits m q h N B w : Nat → Nat} {σ : Nat → Type}
    {both : Bool} {cut : Nat → Nat → Nat}

theorem Original.random {W : RawPermit P bits m q h N B w} {Y : RawPolicy P bits m σ}
    (same : ∀ {J R C U V} {X : Randomize.Meter.Mode w C both}, W J R C U V X →
      ∀ (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
        (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
        (A : Actors P bits m), (∀ z, Game.QueryBound (A z) (q z+1)) →
        ∀ coverage : Bool, (coverage = true → both = true) →
        ∀ z k, 1 ≤ k → ∀ i : Fin (w z),
        let D := Audit.rawTests J (C i.val) (U i.val) hh e fill pad A coverage
        D z k = D z (cut z k)) :
    Original.Stable (RawCert W Y both) cut := by
  rintro _ _ ⟨R,V,X,hh,e,fill,pad,A,coverage,allowed,admit,_,_,_,_,_⟩ z k pos
  unfold Randomize.raw
  apply congrArg Phase.collect
  funext i
  exact same admit hh e fill pad _ (Actor.originals_limit q A) coverage allowed z k pos i

theorem Tagged.random {W : FlexPermit P bits m q h N B w} {Y : FlexPolicy P bits m q σ}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    (same : ∀ {J R C U V} {X : Randomize.Meter.Mode w C both}, W J R C U V X →
      ∀ (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
        (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
        (A : Derived.Actors P bits m q), (∀ z tags, Game.QueryBound (A z tags) (q z+1)) →
        ∀ coverage : Bool, (coverage = true → both = true) →
        ∀ z k, 1 ≤ k → ∀ i : Fin (w z),
        let D := Audit.flexTests J (C i.val) (U i.val) hh e enc fill pad A coverage
        D z k = D z (cut z k)) :
    Tagged.Stable (FlexCert W Y e both) cut := by
  rintro _ _ ⟨R,V,X,hh,enc,fill,pad,A,coverage,allowed,admit,_,_,_,_,_⟩ z k pos
  unfold Randomize.flex
  apply congrArg Phase.collect
  funext i
  exact same admit hh enc fill pad _ (Actor.tagged_limit A) coverage allowed z k pos i

end Proofs.BeeKEM.Security.Oracle.RandomBits
