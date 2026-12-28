module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveOutput

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet

open MeasureTheory Batch.Path
open Route.Meter (Designs Implement Bounded)

abbrev Sheets (m q L : Nat → Nat) := fun z ↦ Sheet (m z) (q z) (L z)

abbrev Family (P : Nat → Suite) (m q h L : Nat → Nat) (I σ : Nat → Type) :=
  ∀ z : Nat, Nat → Factory (P z) (m z) (q z) (h z) (L z) (I z) (σ z)

abbrev Original (P : Nat → Suite) (m q h L : Nat → Nat) (σ : Nat → Type) :=
  Family P m q h L (fun _ ↦ Unit) σ

abbrev DerivedPlan (P : Nat → Suite) (m q h L : Nat → Nat) (σ : Nat → Type) :=
  Family P m q h L (fun z ↦ Tags (P z) (q z)) σ

variable {P : Nat → Suite} {m q h L bits : Nat → Nat} {I σ : Nat → Type}

def series (m q L : Nat → Nat) : Designs (Sheets m q L) m q L (fun _ ↦ 1) :=
  fun _ k ↦ atWindow k

def jobs (m q L : Nat → Nat) : Implement (series m q L) :=
  fun _ k s ↦ s.program k

theorem bounded (m q L : Nat → Nat) :
    Bounded (jobs m q L) (fun z ↦ cost (m z) (q z) (L z)) :=
  fun _ k _ s ↦ s.program_within k

variable (F : Family P m q h L I σ) (d : Nat → Nat)

def engines : Engines P (Sheets m q L) m q h I σ :=
  fun z k ↦ (F z k).compile

structure Fast : Prop where
  depth : PolyBound d
  single : ∃ u, PolyBound u ∧ ∀ z k, 1 ≤ k → (F z k).Within (u z)

theorem budget (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) (ok : Fast F d) :
    Budget (jobs m q L) d (engines F) := by
  obtain ⟨u,pu,single⟩ := ok.single
  exact ⟨pl,ok.depth,⟨_,cost_poly pm pq pl,bounded m q L⟩,
    ⟨_,Factory.cost_poly pm pq pl pu,fun z k hk ↦ (F z k).within (single z k hk)⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (start : ∀ z, Tags (P z) (q z) → I z)
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q)

def Allowed : Prop := ∀ z k, 1 ≤ k → (F z k).Allowed (d z) (start z) (S z) (A z)

def policy : Policies P (Sheets m q L) m q h :=
  fun z k ↦ (F z k).policy (d z) (start z)

theorem supported (ok : Allowed F d start S A) :
    Supported (series m q L) (policy F d start) S A :=
  fun z k hk ↦ (F z k).supports (d z) (start z) (S z) (A z) k (ok z k hk)

def Full (D : ∀ z, Data (User (m z)) (Draw (P z) (m z) (q z) (h z)) (P z) (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let t := Public.visible (((D z).derived (f z)).game.run (A z (Derived.tags x))
      k (fun _ ↦ false) (x,y))
    Game.Accept k true t → (F z k).Hit (d z) (start z) x k t

theorem covers {D : ∀ z, Data (User (m z)) (Draw (P z) (m z) (q z) (h z)) (P z) (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (ok : Full F d start S A D f) :
    ∀ z k, 1 ≤ k →
      Covers (series m q L z k) (policy F d start z k) (S z) (A z) (D z) (f z) :=
  fun z k hk ↦ ((F z k).covers_iff (d z) (start z) (S z) (A z) (D z) (f z) k).mpr (ok z k hk)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet
