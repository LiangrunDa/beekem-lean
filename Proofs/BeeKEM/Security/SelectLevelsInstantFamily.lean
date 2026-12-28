module

public import Proofs.BeeKEM.Security.SelectLevelsInstantTagged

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

namespace Immediate

open Forecast (expanded longer)

abbrev Tests (m : Nat → Nat) := ∀ z, EndFilter.Test (User (m z))

abbrev States (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Instant.Memory (m z) (P z) (bits z) (σ z)

def Paid (q : Nat → Nat) (F : Tests m) : Prop :=
  ∃ v : Nat → Nat, PolyBound v ∧ ∀ z, EndFilter.priced (F z) (q z+1) (v z)

def FlexFixed (T : Tagged P bits m q σ (fun _ ↦ 0)) : Prop :=
  ∃ p : ∀ z, Instant.Rule (User (m z)),
    ∀ z ids, Instant.Strict (p z) (flexPlayer T 0 z ids)

def RawFixed (q : Nat → Nat) (A : Phase.Private.Original P bits m σ (fun _ ↦ 0)) : Prop :=
  ∃ p : ∀ z, Instant.Rule (User (m z)), ∀ z, Instant.Strict (p z) (rawPlayer q A 0 z)

variable {α : Nat → Type} [∀ z, Reserve.Policy (User (m z)) (α z)]
    {T : Tagged P bits m q σ (fun _ ↦ 0)} {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}
    (fill : ∀ z, (P z).SK) (w : Schedule q) (d : ∀ z, α z) (F : Tests m)

def tagged (T : Tagged P bits m q σ (fun _ ↦ 0)) :
    Tagged P bits m (expanded m q) (States P bits m σ) (fun _ ↦ 0) :=
  fun z j ↦ ⟨Instant.tagged (fill z) (d z) (w.win z) (F z) (T z j).value,
    (T z j).steps+4⟩

def original (A : Phase.Private.Original P bits m σ (fun _ ↦ 0)) :
    Phase.Private.Original P bits m (States P bits m σ) (fun _ ↦ 0) :=
  fun z j ↦ ⟨Instant.outer (fill z) (d z) (w.win z) (F z) (q z) (A z j).value,
    (A z j).steps+4⟩

theorem flex_player (i z : Nat) :
    flexPlayer (tagged fill w d F T) i z = fun ids ↦
      Instant.player (fill z) (d z) (w.win z) (F z)
        (flexPlayer T i z (ids ∘ Collect.slot (longer m q z))) :=
  funext fun ids ↦ Instant.select _ _ _ _ (fix T i z) ids

theorem raw_player (i z : Nat) :
    rawPlayer (expanded m q) (original fill w d F A) i z =
      Instant.player (fill z) (d z) (w.win z) (F z) (rawPlayer q A i z) :=
  Instant.outer_code _ _ _ _ _ (fix A i z)

theorem flex_fixed : FlexFixed (tagged fill w d F T) := by
  refine ⟨fun z ↦ Instant.flags (d z),fun z ids ↦ ?_⟩
  rw [flex_player]
  exact Instant.fixed _ _ _ _ _

theorem raw_fixed : RawFixed (expanded m q) (original fill w d F A) := by
  refine ⟨fun z ↦ Instant.flags (d z),fun z ↦ ?_⟩
  rw [raw_player]
  exact Instant.fixed _ _ _ _ _

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem flex_fast (paid : Paid q F) (ok : FlexFast T) : FlexFast (tagged fill w d F T) := by
  obtain ⟨⟨p,pp,start⟩,u,pu,old⟩ := ok
  obtain ⟨v,pv,lim⟩ := paid
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,Instant.cost_poly pm pq pu pv,fun z j ↦ Instant.fits (old z j) (w.cap z) (lim z)⟩

theorem raw_fast (paid : Paid q F) (ok : RawFast q A) : RawFast (expanded m q) (original fill w d F A) := by
  obtain ⟨⟨p,pp,start⟩,u,pu,old⟩ := ok
  obtain ⟨v,pv,lim⟩ := paid
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,Instant.cost_poly pm pq pu pv,fun z j ↦ Instant.outer_cost (old z j) (w.cap z) (lim z)⟩

end Immediate

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
