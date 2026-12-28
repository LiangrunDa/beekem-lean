module

public import Proofs.BeeKEM.Security.SelectLevelsSharedWithin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

open Concentration

variable {I : Type} {μ : Weights (Transcript (User m))}
    {f : Transcript (User m) → I} {U : Transcript (User m) → Prop} {u δ : ℝ≥0∞}

theorem cover [Fintype I] (bound : Couple.Bound μ (pair hh k i U f) u) (tiny : u < δ^2) :
    ∃ C : I → Template m q,
      μ.value (miss hh k i U f C) ≤ ((Fintype.card I * width m q : Nat) : ℝ≥0∞) * δ := by
  let cell (a : I) (t : Transcript (User m)) := U t ∧ f t = a
  choose C use using fun a : I ↦ within (U := cell a) (hh := hh) (k := k) (i := i) bound tiny
    (fun _ ht _ hr bad ↦ ⟨ht.1,hr.1,ht.2.trans hr.2.symm,bad⟩)
  have few := Couple.many μ (fun a t ↦ cell a t ∧ ¬Accepts hh k i t (C a)) use
  rw [Nat.cast_mul,mul_assoc]
  exact ⟨C,(μ.mono fun t ht ↦ ⟨f t,⟨ht.1,rfl⟩,ht.2⟩).trans few⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
