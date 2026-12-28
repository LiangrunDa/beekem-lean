module

public import Proofs.BeeKEM.Security.SelectLevelsBoundary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

open Criterion

local notation "μ" => law (draws S m q h) (uniform n)
local notation "θ" => critical part hh K e f k A i S

noncomputable def extensionRate (r : Fin L) (B : Boundary m h i) (c : B.Next) : ℝ≥0∞ :=
  μ (failure part hh K e f k A i r (extendAt i B.val c.val))

local notation "price" => extensionRate part hh K e f k A i S

theorem critical_gt (δ : ℝ≥0∞) :
    δ < θ ↔ ∃ r, ∃ B : Boundary m h i, ∀ c : B.Next, δ < price r B c := by
  rw [← not_le,← reaches_iff,Reaches,not_forall]
  refine exists_congr fun r ↦ ?_
  rw [not_le,Criterion.blocked_iff]
  exact exists_congr fun _ ↦ forall_congr' fun _ ↦ not_le

theorem critical_le_iff (δ : ℝ≥0∞) :
    θ ≤ δ ↔ ∀ r (B : Boundary m h i), ∃ c : B.Next, price r B c ≤ δ := by
  rw [← not_lt, critical_gt]
  push Not
  rfl

theorem critical_dual :
    θ = ⨆ r, ⨆ B : Boundary m h i, ⨅ c : B.Next, price r B c := by
  apply le_antisymm
  · apply (critical_le_iff part hh K e f k A i S _).mpr
    intro r B
    obtain ⟨c,best⟩ := B.min_next (price r B)
    exact ⟨c,best.trans_le (le_iSup_of_le r (le_iSup_of_le B le_rfl))⟩
  refine iSup_le fun r ↦ iSup_le fun B ↦ ?_
  obtain ⟨c,small⟩ := (critical_le_iff part hh K e f k A i S _).mp le_rfl r B
  exact (iInf_le _ c).trans small

theorem minimax :
    (⨅ a, ⨆ c, μ (itemFailure part hh K e f k A i a c)) =
      ⨆ r, ⨆ B : Boundary m h i, ⨅ c : B.Next, price r B c :=
  critical_dual part hh K e f k A i S

theorem lower_certificate (pos : 0 < θ) :
    ∃ r, ∃ B : Boundary m h i, ∀ c : B.Next, θ ≤ price r B c := by
  classical
  obtain ⟨r,B,_⟩ := (critical_gt part hh K e f k A i S 0).mp pos
  let X := Fin L × Boundary m h i
  let w : X → ℝ≥0∞ := fun x ↦ ⨅ c : x.2.Next, price x.1 x.2 c
  let _ : Nonempty X := ⟨(r,B)⟩
  let _ := Fintype.ofFinite X
  obtain ⟨⟨s,T⟩,_,top⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨s,T,fun c ↦ ?_⟩
  rw [critical_dual]
  refine iSup_le fun a ↦ iSup_le fun U ↦ ?_
  exact (top (a,U) (Finset.mem_univ _)).trans (iInf_le _ c)

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
