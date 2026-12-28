module

public import Proofs.BeeKEM.Security.SelectLevelsRounds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Links

variable {E : Evidence m q h} {M : Profile m q} {C : Criterion m q h}
    {a b : Address m q h} {i : Slot q} {s : Finset (Address m q h)}

theorem escapes :
    C.greedy.mark a = true ↔
      ∀ X : Finset (Address m q h), a ∈ X → ∃ b ∈ X, ¬ High C (trapped X b) := by
  constructor
  · intro on X mem
    by_contra! every
    exact (unmarked_iff.mpr ⟨X,mem,fun b hb ↦ mem_peel.mpr (every b hb)⟩) on
  intro ok
  by_contra no
  obtain ⟨X,mem,post⟩ := unmarked_iff.mp no
  obtain ⟨b,inside,low⟩ := ok X mem
  exact low (mem_peel.mp (post inside))

end Links

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

open Links

local notation "ν" => law (draws S m q h) (uniform n)
local notation "θ" => critical part hh K e f k A i S

local notation "C" => marginal part hh K e f k A i S

noncomputable def pressure (r : Fin L) (X : Finset (Address m q h)) (a : Address m q h) :=
  ν (occurrences part hh K e f k A i r (trapped X a))

local notation "rateAt" => pressure part hh K e f k A i S

theorem pressure_iff (δ : ℝ≥0∞) :
    θ ≤ δ ↔ ∀ r : Fin L, ∀ X : Finset (Address m q h), Links.root hh i ∈ X →
      ∃ a ∈ X, rateAt r X a ≤ δ := by
  rw [← reaches_iff,Reaches]
  refine forall_congr' fun r ↦ ?_
  rw [← root_mark hh,escapes]
  simp only [high_iff,not_lt,pressure]

theorem pressure_rounds (δ : ℝ≥0∞) (init : Finset (Address m q h)) :
    θ ≤ δ ↔ ∀ r : Fin L, Links.root hh i ∉ rounds (C r δ) init (i.val+2) := by
  rw [← reaches_iff,Reaches]
  exact forall_congr' fun _ ↦ (root_rounds _ _ _ _).symm

abbrev RootSet (m : Nat) (hh : 0 < h) (i : Slot q) :=
  {X : Finset (Address m q h) // Links.root hh i ∈ X}

theorem pressure_eq :
    θ = ⨆ r, ⨆ X : RootSet m hh i, ⨅ a : X.val, rateAt r X.val a.val := by
  apply le_antisymm
  · apply (pressure_iff part hh K e f k A i S _).mpr
    intro r X mem
    obtain ⟨a,ha,least⟩ := X.exists_min_image (rateAt r X) ⟨_,mem⟩
    refine ⟨a,ha,le_iSup_of_le r (le_iSup_of_le ⟨X,mem⟩ ?_)⟩
    exact le_iInf fun b ↦ least b.val b.property
  refine iSup_le fun r ↦ iSup_le fun X ↦ ?_
  obtain ⟨a,ha,low⟩ := (pressure_iff part hh K e f k A i S _).mp le_rfl r X.val X.property
  exact (iInf_le _ ⟨a,ha⟩).trans low

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
