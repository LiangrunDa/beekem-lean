module

public import Proofs.BeeKEM.Security.SelectLevelsReserveSum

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

namespace Forecast

open Lottery.Retry (mean)

def expanded (m q : Nat → Nat) := fun z ↦ Reserve.big (m z) (q z)

theorem poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (expanded m q) :=
  Reserve.big_poly pm pq

theorem longer (m q : Nat → Nat) (z : Nat) : q z ≤ expanded m q z :=
  Reserve.le_big _ _

theorem upper (m q : Nat → Nat) (z : Nat) : Nat.clog 2 (q z+2) ≤ height (expanded m q) z :=
  (Nat.clog_mono_right 2 (Nat.add_le_add_right (longer m q z) 2)).trans (Family.enough _ z)

abbrev Plans (m q : Nat → Nat) := ∀ z, Reserve.Plan (m z) (q z)

abbrev Menus (m q : Nat → Nat) := ∀ z, Finset (Reserve.Plan (m z) (q z))

abbrev Memory (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Reserve.Memory (m z) (P z) (bits z) (σ z)

variable {r : Nat → Nat} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (fill : ∀ z, (P z).SK) (w : Schedule q) (a : Target.Selectors m q) (d : Plans m q)

def tagged (T : Tagged P bits m q σ r) : Tagged P bits m (expanded m q) (Memory P bits m σ) r :=
  fun z j ↦ ⟨Reserve.tagged (fill z) (d z) (w.win z) (a z).2.2.1 (T z j).value,
    (T z j).steps+4⟩

def original (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory P bits m σ) r :=
  fun z j ↦ ⟨Reserve.outerMachine (fill z) (d z) (w.win z) (a z).2.2.1 (A z j).value,
    (A z j).steps+4⟩

theorem flex_player (i z : Nat) :
    flexPlayer (tagged fill w a d T) i z = fun ids ↦
      Reserve.outer (fill z) (d z) (w.win z) (a z).2.2.1
        (flexPlayer T i z (ids ∘ Collect.slot (longer m q z))) :=
  funext fun ids ↦ Reserve.select _ _ _ _ (fix T i z) ids

theorem raw_player (i z : Nat) :
    rawPlayer (expanded m q) (original fill w a d A) i z =
      Reserve.outer (fill z) (d z) (w.win z) (a z).2.2.1 (rawPlayer q A i z) :=
  Reserve.outer_code _ _ _ _ (fix A i z)

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem flex_fast (ok : FlexFast T) : FlexFast (tagged fill w a d T) := by
  obtain ⟨⟨p,pp,start⟩,u,pu,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,Reserve.cost_poly pm pq pu,fun z j ↦ Reserve.fits (old z j) (w.cap z)⟩

theorem raw_fast (ok : RawFast q A) : RawFast (expanded m q) (original fill w a d A) := by
  obtain ⟨⟨p,pp,start⟩,u,pu,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,Reserve.cost_poly pm pq pu,fun z j ↦ Reserve.outer_cost (old z j) (w.cap z)⟩

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
