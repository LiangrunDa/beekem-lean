module

public import Proofs.BeeKEM.Security.SelectLevelsFilterActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Separation

open Forecast (expanded longer upper Memory FlexOne RawOne)
open Lottery.Retry (mean)

abbrev Indices (q L : Nat → Nat) := ∀ z, Fin (FilterBook.count (q z) (L z))

variable {r : Nat → Nat} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (fill : ∀ z, (P z).SK) (w : Schedule q) (a : Target.Selectors m q) (d : Indices q L)

noncomputable def tagged (T : Tagged P bits m q σ r) : Tagged P bits m (expanded m q) (Forecast.Memory P bits m σ) r :=
  fun z j ↦ ⟨FilterBook.tagged (fill z) (w.win z) (a z).2.2.1 (d z) (T z j).value,
    (T z j).steps+4⟩

noncomputable def original (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Forecast.Memory P bits m σ) r :=
  fun z j ↦ ⟨FilterBook.outerMachine (fill z) (w.win z) (a z).2.2.1 (d z) (A z j).value,
    (A z j).steps+4⟩

theorem flex_player (i z : Nat) :
    flexPlayer (tagged fill w a d T) i z = fun ids ↦
      FilterBook.outer (fill z) (w.win z) (a z).2.2.1 (d z)
        (flexPlayer T i z (ids ∘ Collect.slot (longer m q z))) :=
  funext fun ids ↦ FilterBook.select _ _ _ _ (fix T i z) ids

theorem raw_player (i z : Nat) :
    rawPlayer (expanded m q) (original fill w a d A) i z =
      FilterBook.outer (fill z) (w.win z) (a z).2.2.1 (d z) (rawPlayer q A i z) :=
  FilterBook.outer_code _ _ _ _ (fix A i z)

variable (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)
include pm pq pL

theorem flex_fast (ok : FlexFast T) : FlexFast (tagged fill w a d T) := by
  obtain ⟨⟨p,pp,start⟩,u,pu,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,FilterBook.cost_poly pm pq pL pu,fun z j ↦ FilterBook.fits (old z j) (w.cap z)⟩

theorem raw_fast (ok : RawFast q A) : RawFast (expanded m q) (original fill w a d A) := by
  obtain ⟨⟨p,pp,start⟩,u,pu,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,FilterBook.cost_poly pm pq pL pu,fun z j ↦ FilterBook.outer_cost (old z j) (w.cap z)⟩

end Separation

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
