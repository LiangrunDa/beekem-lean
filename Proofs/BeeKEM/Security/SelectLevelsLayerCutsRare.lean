module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsPlayer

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

namespace LayerBooks

open LayerCuts (seed rate fits charge excess invariant)
open Attention (noEdit)
open Prefixes (onEligible)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

open Exclusion (Prior)
open LayerCuts (Space sampleSet)

variable {D : Nat → Prior m q} {U : Nat → Nat}

def tests (pq : PolyBound q) (d : Target.Selectors m q) (D : Nat → Prior m q) (a : Nat) :
    PublicEvent m :=
  fun z k t ↦ Prefixes.tests d D a z k t ∨ present d (scale pq (Exclusion.scale a)) z k t

theorem tests_common (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (D : Nat → Prior m q) (a : Nat) : Admission.Common d (tests pq d D a) :=
  Exclusion.common_or pm pq (Prefixes.tests_common pm pq d D a) (common pm pq _ d)

def rare (d : Target.Selectors m q) (U : Nat → Nat) (p : PublicEvent m) :=
  ∀ z k t, p z k t →
    let Z := z^(U z)+1
    let i := (d z).2.2.1
    let h := height q z
    ¬ fits h k Z i t ∧
      rate h Z * (sampleSet (seed (h := h)) k i t).card <
        Fintype.card (LayerCuts.Space (m z) (q z) h)

theorem conditions {pq : PolyBound q} (no : Exclusion.restricts d (tests pq d D) U p) :
    Exclusion.pointwise d D U p ∧ Prefixes.rare d U p ∧ rare d U p := by
  have old : Exclusion.restricts d (Prefixes.tests d D) U p := by
    intro z k t yes
    obtain ⟨big,none⟩ := no z k t yes
    exact ⟨big,fun a low seen ↦ none a low (.inl seen)⟩
  refine ⟨(Prefixes.conditions old).1,(Prefixes.conditions old).2,?_⟩
  intro z k t yes
  have miss : ¬ present d (scale pq (Exclusion.scale (U z))) z k t :=
    fun hit ↦ (no z k t yes).2 (U z) le_rfl (.inr hit)
  exact ⟨fun hit ↦ miss (LayerCuts.dense hit),lt_of_not_ge miss⟩

theorem rare.large (no : rare d U p) (yes : p z k t) (need : Attention.eligible d z k t) :
    let hh := Varying.positive q z
    let i := (d z).2.2.1
    z^(U z)+1 < LayerCuts.charge hh k i t * (q z+1)^LayerCuts.excess hh i t := by
  have good := Retention.mandatory (Varying.positive q z)
    ((need.2.1.checked need.2.2.1).mpr need.2.2.2.2)
  exact lt_of_not_ge fun le ↦ (no z k t yes).1
    ⟨_,_,good,LayerCuts.base_inside good,(LayerCuts.cost_dual (Varying.positive q z) good).trans le⟩

theorem rare.eventually (no : rare d U p) (rise : Growing U) (J H : IntervalBudget) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → Attention.eligible d z k t →
      localChoice d J z k t → ¬ few d H z k t := by
  obtain ⟨N,cap⟩ := Exclusion.superpoly rise (combine J H).poly
  refine ⟨N,fun z hz k t yes need chosen small ↦ ?_⟩
  obtain ⟨α,inst,live,F,sym,hit⟩ := chosen
  exact (no.large yes need).not_ge
    ((Nat.mul_le_mul (LayerCuts.dense_le sym need.2.1 hit) small).trans (cap z hz).le)

theorem rare.grows (pq : PolyBound q) (no : rare d U p) (rise : Growing U)
    (J : IntervalBudget) (r : Nat) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → Attention.eligible d z k t →
      localChoice d J z k t → r < LayerCuts.excess (Varying.positive q z) (d z).2.2.1 t := by
  let H : IntervalBudget := ⟨_,Phase.Learning.BatchFit.Many.Meter.pow_poly
    (pq.add (PolyBound.const 1)) r,fun _ ↦ Nat.pow_pos (Nat.succ_pos _)⟩
  obtain ⟨N,cap⟩ := no.eventually rise J H
  exact ⟨N,fun z hz k t yes need chosen ↦ lt_of_not_ge fun le ↦
    cap z hz k t yes need chosen (Nat.pow_le_pow_right (Nat.succ_pos _) le)⟩

end LayerBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
