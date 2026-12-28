module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsPlayer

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

namespace HistBooks

open Histograms (pool choice fits bill)
open Attention (noEdit)
open Prefixes (onEligible)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

open Exclusion (Prior)

variable {D : Nat → Prior m q} {U : Nat → Nat}

def tests (pq : PolyBound q) (d : Target.Selectors m q) (D : Nat → Prior m q) (a : Nat) :
    PublicEvent m :=
  fun z k t ↦ LayerBooks.tests pq d D a z k t ∨ present d (scale pq (Exclusion.scale a)) z k t

theorem tests_common (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (D : Nat → Prior m q) (a : Nat) : Admission.Common d (tests pq d D a) :=
  Exclusion.common_or pm pq (LayerBooks.tests_common pm pq d D a) (common pm pq _ d)

def rare (d : Target.Selectors m q) (U : Nat → Nat) (p : PublicEvent m) :=
  ∀ z k t, p z k t →
    let Z := z^(U z)+1
    let i := (d z).2.2.1
    let h := height q z
    let hh := Varying.positive q z
    (∀ a L, choice h a L k i t → Z < bill hh a i t * L) ∧
      (h+1)*(q z+2)*Z * (LayerCuts.sampleSet (pool (m z) (q z) h) k i t).card <
        Fintype.card (Histograms.Space (m z) (q z) h)

theorem conditions {pq : PolyBound q} (no : Exclusion.restricts d (tests pq d D) U p)
    (need : ∀ z k t, p z k t → Attention.eligible d z k t) :
    Exclusion.pointwise d D U p ∧ Prefixes.rare d U p ∧ LayerBooks.rare d U p ∧ rare d U p := by
  have old : Exclusion.restricts d (LayerBooks.tests pq d D) U p := by
    intro z k t yes
    obtain ⟨big,none⟩ := no z k t yes
    exact ⟨big,fun a low seen ↦ none a low (.inl seen)⟩
  obtain ⟨one,two,three⟩ := LayerBooks.conditions old
  refine ⟨one,two,three,?_⟩
  intro z k t yes
  have miss : ¬ present d (scale pq (Exclusion.scale (U z))) z k t :=
    fun hit ↦ (no z k t yes).2 (U z) le_rfl (.inr hit)
  exact ⟨fun _ _ sym ↦ lt_of_not_ge fun le ↦ miss (Histograms.dense (need z k t yes).2.1
    (Histograms.fits_of_bill sym le)),lt_of_not_ge miss⟩

theorem rare.expensive (no : rare d U p) (rise : Growing U) (J H : IntervalBudget) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → ∀ a, choice (height q z) a (J.amount z) k (d z).2.2.1 t →
      H.amount z < bill (Varying.positive q z) a (d z).2.2.1 t := by
  obtain ⟨N,cap⟩ := Exclusion.superpoly rise (LayerBooks.combine H J).poly
  exact ⟨N,fun z hz k t yes a hit ↦ lt_of_not_ge fun le ↦
    ((no z k t yes).1 a _ hit).not_ge
      ((Nat.mul_le_mul_right (J.amount z) le).trans (cap z hz).le)⟩

theorem rare.grows (pm : PolyBound m) (pq : PolyBound q) (no : rare d U p)
    (rise : Growing U) (J : IntervalBudget) (a r : Nat) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → choice (height q z) a (J.amount z) k (d z).2.2.1 t →
      r < (Strata.above (Varying.positive q z) (d z).2.2.1 t a).card := by
  obtain ⟨N,cap⟩ := Exclusion.superpoly rise (fixed pm pq a r J).poly
  refine ⟨N,fun z hz k t yes hit ↦ lt_of_not_ge fun le ↦ ?_⟩
  apply ((no z k t yes).1 a _ hit).not_ge
  apply le_trans _ (cap z hz).le
  unfold bill Histograms.price
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) le))

end HistBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
