module

public import Proofs.BeeKEM.Security.PhaseLearningColorCoord
public import Proofs.BeeKEM.Security.PhaseLearningJointFit
public import Proofs.BeeKEM.Security.PhaseLearningClosureLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

variable {m q B W k d : Nat} {pool : Set (Trace m)} {C : Teach.Plan m q B W}
    {D : Online m q B}

abbrev labels (C : Teach.Plan m q B W) (pool : Set (Trace m)) : Labeling pool m q B :=
  Teach.Closure.entire C pool

theorem covers_iff : Covers C k pool D ↔ (labels C pool).Covers D k :=
  ⟨fun ok v ↦ ok v.1 v.2,fun ok v hv ↦ ok ⟨v,hv⟩⟩

theorem feasible_iff : Feasible C k pool ↔ (labels C pool).Clear k := by
  rw [Labeling.clear_iff]
  exact exists_congr fun _ ↦ covers_iff

theorem feasible_iff_proper (cut : (labels C pool).Coherent) :
    Feasible C k pool ↔ (labels C pool).Individual k ∧ (labels C pool).Proper k :=
  feasible_iff.trans (cut.clear_iff.trans Labeling.wallet_pairs_iff)

theorem feasible_iff_wallets (cut : (labels C pool).Coherent) :
    Feasible C k pool ↔ (labels C pool).WalletPairs k :=
  feasible_iff.trans cut.clear_iff

theorem consistent_words {C : Teach.Plan m q B (W+1)}
    (D : Journal.Words m q W) (field : C.field = D.field)
    (actual : ∀ v ∈ pool, Replayed v) (listed : ∀ v ∈ pool, D.Listed v) :
    (labels C pool).ConsistentCut := by
  have h : (labels C pool).Reached := fun a ↦ actual a.1 a.2
  exact h.consistent_words D (congrArg Feature.cut field)
    fun b s on ↦ listed b.1 b.2 s ((labels C pool).need_subset on)

def grouped (C : Teach.Plan m q B W) (pos : 0 < d) (f : Trace m → Fin d) :
    Teach.Plan m q d W := ⟨pos,C.field,C.keep,f⟩

theorem feasible_grouped (pos : 0 < d) (f : Trace m → Fin d) :
    Feasible (grouped C pos f) k pool ↔
      ((labels C pool).recolor (fun a ↦ f a.1)).Clear k :=
  feasible_iff

theorem feasible_chromatic (pos : 0 < d) (cut : (labels C pool).ConsistentCut) :
    (∃ f, Feasible (grouped C pos f) k pool) ↔
      (labels C pool).Individual k ∧ ((labels C pool).conflicts k).chromaticNumber ≤ d := by
  classical
  rw [SimpleGraph.chromaticNumber_le_iff_colorable,← cut.colorable]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,(feasible_grouped pos f).mp h⟩
  rintro ⟨f,h⟩
  let g : Trace m → Fin d := fun v ↦ if hv : v ∈ pool then f ⟨v,hv⟩ else ⟨0,pos⟩
  refine ⟨g,(feasible_grouped pos g).mpr ?_⟩
  have eq : (fun a : pool ↦ g a.1) = f := by
    funext a
    simp only [g,a.property,dite_eq_left]
  rwa [eq]

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
