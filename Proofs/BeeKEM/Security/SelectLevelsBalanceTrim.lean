module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceDiagonal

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

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

open Attention (mass remaining Slowly Diffuse Law)
open Exclusion (removed together)

variable {F : Spot.Score m} {W : Law m} {p : PublicEvent m}
    {I : Nat → PublicEvent m} {R U : Nat → Nat}

theorem trim (dom : ∀ z k, Spot.Dominated (F z k) (W z k))
    (small : UniformSmall (mass q W (removed p I U))) :
    ByGroups d F p ↔ ByGroups d F (Exclusion.rest p I U) := by
  have add := fun z k ↦ (dom z k).1
  change (∀ G, WindowSmall q (Spot.variation d p G F)) ↔
    ∀ G, WindowSmall q (Spot.variation d (Exclusion.rest p I U) G F)
  rw [← balanced_iff add,← balanced_iff add]
  apply forall_congr'
  intro u
  rw [← window_iff,← window_iff]
  apply Residual.Close.iff_small
  refine small.mono fun z k _ ↦ ?_
  let j := clipped q z k
  have sub : ∀ t, portion (Exclusion.rest p I U) u z j t → portion p u z j t :=
    fun _ yes ↦ ⟨yes.1.1,yes.2⟩
  change ENNReal.ofReal |F z j (portion p u z j) - F z j (portion (Exclusion.rest p I U) u z j)| ≤
    (W z j).value (removed p I U z j)
  rw [(add z j).remove sub]
  refine ((dom z j).2 _).trans ((W z j).mono ?_)
  exact fun t yes ↦ ⟨yes.1.1,fun no ↦ yes.2 ⟨⟨yes.1.1,no⟩,yes.1.2⟩⟩

theorem trim_slow (pm : PolyBound m) (pq : PolyBound q)
    (dom : ∀ z k, Spot.Dominated (F z k) (W z k))
    (iso : Diffuse W d p) (common : ∀ a, Admission.Common d (I a)) :
    ByGroups d F p ↔ Slowly (fun U ↦ ByGroups d F (Exclusion.rest p (together d I) U)) := by
  obtain ⟨V,rise,few⟩ := Exclusion.cut pm pq iso (Exclusion.together_common pm pq common)
  constructor
  · exact fun all ↦ ⟨V,rise,fun U _ le ↦ (trim dom (few U le)).mp all⟩
  intro all
  obtain ⟨U,_,le,ok⟩ := Attention.Slowly.arbitrary all V rise
  exact (trim dom (few U le)).mpr ok

theorem trim_remaining (pm : PolyBound m) (pq : PolyBound q)
    (dom : ∀ z k, Spot.Dominated (F z k) (W z k))
    (common : ∀ a, Admission.Common d (I a)) :
    Slowly (fun R ↦ ByGroups d F (remaining W d R)) ↔
    Slowly (fun R ↦ Slowly fun U ↦
      ByGroups d F (Exclusion.rest (remaining W d R) (together d I) U)) := by
  constructor
  · rintro ⟨V,rise,all⟩
    exact ⟨V,rise,fun R grow le ↦
      (trim_slow pm pq dom (Attention.diffuse_remaining W d grow) common).mp (all R grow le)⟩
  rintro ⟨V,rise,all⟩
  exact ⟨V,rise,fun R grow le ↦
    (trim_slow pm pq dom (Attention.diffuse_remaining W d grow) common).mpr (all R grow le)⟩

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
