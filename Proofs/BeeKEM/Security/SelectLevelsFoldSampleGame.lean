module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleExperiment
public import Proofs.BeeKEM.Security.SelectLevelsConcentrationRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "prob" => originalRate hh K e f k A S

open Registration

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

open Online.Adaptive (Policy)
open Online.Adaptive.Learning (Scheme)

namespace Samples

variable {H W L : Nat} (pos : 0 < H) (i : Slot q) (base : Fin W → Policy m q)
    (p : Transcript (User m) → Prop)

noncomputable def trial (L : Nat) :=
  Online.Adaptive.Learning.experiment μ (Endpoint.run D f B k)
    (fun b u ↦ Endpoint.measurable D f B k (fun _ ↦ u) b) n pos k i base p L

theorem compare (R : Online.Adaptive.Learning.Directory m q W L) :
    let u := Online.Adaptive.Learning.fail pos k i base p R
    let a := active n (mass (prob (fun _ ↦ u)))
    let b := ENNReal.ofReal ((trial hh K e f k A S pos i base p L).risk R)
    a ≤ b ∧ b ≤ a + a := by
  intro u a b
  have calcRisk : b = μ (Empirical.either (Endpoint.run D f B k) n u) :=
    Online.Adaptive.Learning.risk_eq μ (Endpoint.run D f B k)
      (fun b u ↦ Endpoint.measurable D f B k (fun _ ↦ u) b) n pos k i base p L R
  rw [calcRisk]
  unfold a
  by_cases zero : n = 0
  · simp [active,Empirical.either,zero]
  let ev (b : Bool) := Endpoint.actual D f B k (fun _ ↦ u) b
  have eq : Empirical.either (Endpoint.run D f B k) n u = ev true ∪ ev false := by
    ext w
    change (n ≠ 0 ∧ ∃ b, w ∈ ev b) ↔ _
    rw [and_iff_right zero,Set.mem_union,Bool.exists_bool]
    exact or_comm
  simp only [active,ite_eq_right zero,mass,originalRate,measureReal_def,ENNReal.ofReal_max,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change max (μ (ev true)) (μ (ev false)) ≤ μ (Empirical.either (Endpoint.run D f B k) n u) ∧ _
  rw [eq]
  exact ⟨max_le (measure_mono Set.subset_union_left) (measure_mono Set.subset_union_right),
    (measure_union_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))⟩

end Samples

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
