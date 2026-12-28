module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteListed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace RouteMenu

open Levels.Assignment
open Levels.RunBook.Repair (expense)
open Varying (height poly_height)
open Registration
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable (B : Family.Policies.Rules m q) (pos : ∀ z, 0 < B.size z)
    (R : Nat) (d : Target.Selectors m q) (L : Nat → Nat)

def enough : PublicEvent m := fun z k t ↦
  Assignment.minimum (B.entry z k) (Varying.positive q z) k (d z).2.2.1 t ≤ R ∧
    (B.size z)^(m z+1) ≤ (L z+1) * Assignment.product (record B R d z k t)

theorem independent_iff (z k t) :
    near B (independent B pos) R d L z k t ↔
      (B.size z)^(m z+1) ≤ (L z+1) * Assignment.volume (record B R d z k t) :=
  Assignment.uniform_iff _ (pos z)

theorem enough_near (z k t) (ok : enough B R d L z k t) :
    near B (independent B pos) R d L z k t :=
  Assignment.density_of_product (pos z) (Assignment.paid_iff.mpr ok.1) ok.2

def loss (z : Nat) := (L z+1)*((m z+1)*B.size z)^R

theorem loss_poly (pm : PolyBound m) (pl : PolyBound L) : PolyBound (loss B R L) :=
  (pl.add (PolyBound.const 1)).mul
    (pow_poly ((pm.add (PolyBound.const 1)).mul B.poly) R)

theorem near_enough (z k t) (ok : near B (independent B pos) R d L z k t) :
    enough B R d (loss B R L) z k t := by
  have positive : Assignment.positive (record B R d z k t) :=
    Assignment.weights (B.entry z k) R (Varying.positive q z) k (d z).2.2.1 t
  obtain ⟨paid,le⟩ := Assignment.product_of_density (L := L z+1) (pos z) positive ok
  exact ⟨Assignment.paid_iff.mp paid,le.trans (Nat.mul_le_mul_right _
    (Nat.le_succ (loss B R L z)))⟩

theorem scale_iff (pm : PolyBound m) (p : PublicEvent m) :
    (∃ L : Nat → Nat, PolyBound L ∧ ∀ z k t, p z k t → near B (independent B pos) R d L z k t) ↔
    (∃ L : Nat → Nat, PolyBound L ∧ ∀ z k t, p z k t → enough B R d L z k t) := by
  constructor
  · rintro ⟨U,pu,ok⟩
    exact ⟨_,loss_poly B R U pm pu,fun z k t yes ↦
      near_enough B pos R d U z k t (ok z k t yes)⟩
  rintro ⟨U,pu,ok⟩
  exact ⟨U,pu,fun z k t yes ↦ enough_near B pos R d U z k t (ok z k t yes)⟩

end RouteMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
