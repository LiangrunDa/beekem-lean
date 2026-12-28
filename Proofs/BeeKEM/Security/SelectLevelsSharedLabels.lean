module

public import Proofs.BeeKEM.Security.SelectLevelsSharedPlans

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

namespace Sharing

open Attention (Law mass eligible serves noEdit)
open SharedRows (Template Accepts)

variable {d : Target.Selectors m q} {p r : PublicEvent m} {B : Labels m}
    {W : Law m} {C : Guide B q} {z k : Nat}

noncomputable def label (d : Target.Selectors m q) (D : Schedule m q) : Labels m := by
  classical
  exact ⟨fun z ↦ D.size z+1,D.poly.add (PolyBound.const 1),fun z k t ↦
    if h : covered d D z k t then h.choose.castSucc else Fin.last _⟩

variable {D : Schedule m q} {t r' : Transcript (User (m z))}

theorem clash (bad : conflict d p (label d D) z k t r') :
    missing d p D z k t ∨ missing d p D z k r' := by
  classical
  obtain ⟨ht,hr,eq,no⟩ := bad
  by_cases a : covered d D z k t
  · by_cases b : covered d D z k r'
    · have e : a.choose = b.choose := by
        simpa only [label,dite_eq_left a,dite_eq_left b,Fin.castSucc_inj] using eq
      have yes := a.choose_spec
      rw [e] at yes
      exact (yes.compatible b.choose_spec no).elim
    exact .inr ⟨hr,b⟩
  exact .inl ⟨ht,a⟩

theorem thin_label (ok : UniformSmall (mass q W (missing d p D))) :
    Thin W d p (label d D) := by
  refine (ok.add ok).mono fun z k _ ↦ ?_
  rw [← two_mul]
  exact Couple.pressure_le.mpr (Couple.Bound.failure _ fun _ _ ↦ clash)

def Compact (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ D : Schedule m q, UniformSmall (mass q W (missing d p D))

theorem compact_iff (pm : PolyBound m) (pq : PolyBound q) :
    Compact W d p ↔ ∃ B : Labels m, Thin W d p B :=
  ⟨fun ⟨_,ok⟩ ↦ ⟨_,thin_label ok⟩,fun ⟨_,ok⟩ ↦ ⟨_,ok.few pm pq⟩⟩

end Sharing

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
