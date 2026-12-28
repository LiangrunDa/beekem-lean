module

public import Proofs.BeeKEM.Security.SelectLevelsLabels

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

open Links

local notation "ν" => law (draws S m q h) (uniform n)
local notation "θ" => critical part hh K e f k A i S

local notation "C" => marginal part hh K e f k A i S

local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))

variable (R : Labels (Draw P m q h) m q h)

def Released (δ : ℝ≥0∞) : Prop :=
  ∀ r : Fin L, ∀ X : Finset (Address m q h), Links.root hh i ∈ X →
    ∃ a ∈ X, labelCost part hh K e f k A i S R r (trapped X a) ≤ δ

local notation "test" => Released part hh K e f k A i S

theorem released_rounds (δ : ℝ≥0∞) (X : Finset (Address m q h)) :
    test R δ ↔ ∀ r, Links.root hh i ∉
      rounds (labelCheck part hh K e f k A i S R r δ) X (i.val+2) := by
  refine forall_congr' fun r ↦ ?_
  rw [root_rounds,← root_mark hh,escapes]
  simp only [high_label,not_lt]

def exceptions : Set (Trial P n m q h) :=
  {w | ∃ b, let t := Endpoint.run D f B k b w;
    Screen.Accept k i.val t ∧ ¬ R w.1 t (HeaderLog.equalities (table w.1))}

noncomputable def exceptionRate :=
  ν (exceptions hh K e f k A i R)

theorem exception_bound (r : Fin L) (p : Evidence m q h → Prop) :
    labelCost part hh K e f k A i S Labels.actual r p ≤
      labelCost part hh K e f k A i S R r p + exceptionRate hh K e f k A i S R := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro w ⟨b,hit,group,same,eq,yes⟩
  change same = HeaderLog.equalities (table w.1) at eq
  subst same
  by_cases good : R w.1 (Endpoint.run D f B k b w) (HeaderLog.equalities (table w.1))
  · exact .inl ⟨b,hit,group,_,good,yes⟩
  exact .inr ⟨b,hit,good⟩

theorem all_zero : exceptionRate hh K e f k A i S Labels.all = 0 := by
  have eq : exceptions hh K e f k A i Labels.all = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_,_,no⟩ ↦ no (Labels.allows _ _)
  rw [exceptionRate,eq,measure_empty]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

open Phase.Private.Single
variable (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
include locked limit

theorem actual_released_iff (δ : ℝ≥0∞) :
    test Labels.actual δ ↔ θ ≤ δ := by
  rw [pressure_iff]
  simp only [Released,pressure,actual_cost part hh K e f k A i S locked limit]

theorem critical_with_exceptions {δ : ℝ≥0∞} (pass : test R δ) :
    θ ≤ δ + exceptionRate hh K e f k A i S R := by
  apply (actual_released_iff part hh K e f k A i S locked limit _).mp
  intro r X mem
  obtain ⟨a,inside,low⟩ := pass r X mem
  exact ⟨a,inside,(exception_bound part hh K e f k A i S R r _).trans (add_le_add_left low _)⟩

theorem released_all {δ : ℝ≥0∞} (pass : test Labels.all δ) :
    Reaches part hh K e f k A i S δ := by
  rw [reaches_iff]
  simpa only [all_zero,add_zero] using
    critical_with_exceptions part hh K e f k A i S Labels.all locked limit pass

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
