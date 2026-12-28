module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteRules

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

variable (B : Family.Policies.Rules m q) (R : Nat) (d : Target.Selectors m q)
    (p : PublicEvent m)

def Listed : Prop :=
  ∃ s : Nat → Nat, PolyBound s ∧
    ∃ f : ∀ z, Nat → Fin (s z+1) → Assignment.Route (m z) (B.size z),
      ∀ z k t, p z k t → ∃ j, Assignment.valid (record B R d z k t) (f z k j)

def Frequent : Prop :=
  ∃ L : Nat → Nat, PolyBound L ∧ ∃ D : Prior B,
    ∀ z k t, p z k t → near B D R d L z k t

theorem listed_frequent (yes : Listed B R d p) : Frequent B R d p := by
  obtain ⟨s,ps,f,hit⟩ := yes
  let D : Prior B := fun z k ↦
    ⟨Fin (s z+1),inferInstance,inferInstance,f z k⟩
  refine ⟨s,ps,D,fun z k t mem ↦ ?_⟩
  obtain ⟨j,works⟩ := hit z k t mem
  have pos : 0 < ((D z k).accepted (record B R d z k t)).card :=
    Finset.card_pos.mpr ⟨j,(D z k).mem_accepted.mpr works⟩
  change Fintype.card (Fin (s z+1)) ≤ (s z+1) * _
  rw [Fintype.card_fin]
  exact Nat.le_mul_of_pos_right _ pos

theorem frequent_listed (pm : PolyBound m) (yes : Frequent B R d p) : Listed B R d p := by
  obtain ⟨L,pl,D,hit⟩ := yes
  let s := fun z ↦ Assignment.Pool.width (m z) (B.size z) R (L z)
  have ps : PolyBound s := Assignment.Pool.width_poly pm B.poly pl R
  let f : ∀ z, Nat → Fin (s z+1) → Assignment.Route (m z) (B.size z) :=
    fun z k ↦ Fin.cases ((D z k).draw (Classical.choice (D z k).live)) ((D z k).book R (L z))
  refine ⟨s,ps,f,fun z k t mem ↦ ?_⟩
  obtain ⟨j,ok⟩ := (D z k).covers (hit z k t mem)
  exact ⟨Fin.succ j,by simpa only [f,Fin.cases_succ] using ok⟩

theorem listed_iff (pm : PolyBound m) : Listed B R d p ↔ Frequent B R d p :=
  ⟨listed_frequent B R d p,frequent_listed B R d p pm⟩

end RouteMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
