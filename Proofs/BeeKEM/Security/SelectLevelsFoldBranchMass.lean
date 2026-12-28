module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

open Concentration (Weights)

def nonempty (p : Event m) := ∃ t, p t

def above (μ : Weights (Transcript (User m))) (τ : ℝ≥0∞) (p : Event m) := τ < μ.value p

def rest (g : Request m q) (k R : Nat) (p : Event m) (B : Word m q d → ArrayAt m q) : Event m :=
  fun t ↦ p t ∧ ¬ ∃ w, covers g k R (B w) t

theorem exact_cover (stop : ¬ Fork g k R nonempty d p) :
    ∃ B : Word m q d → ArrayAt m q, ∀ t, p t → ∃ w, covers g k R (B w) t := by
  obtain ⟨D,few,hits⟩ := compile (fun ⟨_,bad⟩ ↦ bad) stop
  refine ⟨fun w ↦ (D w).1,fun t yes ↦ ?_⟩
  obtain ⟨w,h⟩ := hits t yes
  exact ⟨w,h.resolve_right (fun bad ↦ few w ⟨t,bad⟩)⟩

variable {μ : Weights (Transcript (User m))} {τ δ : ℝ≥0∞}

theorem union_le {J : Type} [Fintype J] {A : Event m} (f : J → Event m)
    (inc : ∀ t, A t → ∃ j, f j t) (low : ∀ j, μ.value (f j) ≤ τ) :
    μ.value A ≤ Fintype.card J * τ := by
  have h := μ.exists_le f univ
  simp only [mem_univ,true_and] at h
  refine (μ.mono inc).trans (h.trans ?_)
  refine (sum_le_sum fun j _ ↦ low j).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]

theorem cover (stop : ¬ Fork g k R (above μ τ) d p) :
    ∃ B : Word m q d → ArrayAt m q,
      μ.value (rest g k R p B) ≤ length m q d * τ := by
  have empty : ¬above μ τ (fun _ ↦ False) := by simp [above,μ.empty]
  obtain ⟨D,few,hits⟩ := compile empty stop
  refine ⟨fun w ↦ (D w).1,union_le (fun w ↦ (D w).2) ?_ fun w ↦ not_lt.mp (few w)⟩
  rintro t ⟨yes,miss⟩
  obtain ⟨w,h⟩ := hits t yes
  exact ⟨w,h.resolve_left fun ok ↦ miss ⟨w,ok⟩⟩

theorem split_bound (stop : ¬ Fork g k R (above μ τ) d p)
    (sparse : ∀ M : ArrayAt m q, μ.value (fun t ↦ p t ∧ covers g k R M t) ≤ δ) :
    μ.value p ≤ length m q d * (δ + τ) := by
  obtain ⟨B,low⟩ := cover stop
  rw [μ.split p (fun t ↦ ∃ w, covers g k R (B w) t),mul_add]
  refine add_le_add (union_le (fun w t ↦ p t ∧ covers g k R (B w) t) ?_ (fun w ↦ sparse (B w))) low
  rintro t ⟨hp,w,yes⟩
  exact ⟨w,hp,yes⟩

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
