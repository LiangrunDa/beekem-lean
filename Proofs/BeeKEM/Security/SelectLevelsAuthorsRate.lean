module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsReal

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
local notation "ε" => repeats S m q h
local notation "prob" => originalRate hh K e f k A S

variable (p r : Transcript (User m) → Prop)

theorem event_zero (all : TracePlan.Supports hh K e f k A (fun t ↦ ¬ p t)) :
    mass (prob (fun _ ↦ p)) = 0 := by
  refine mass_zero fun b ↦ ?_
  have eq : Endpoint.actual D f B k (fun _ ↦ p) b = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun v mem ↦ all b v mem
  rw [originalRate,eq,measureReal_empty]

theorem diff_le_mass : ENNReal.ofReal |diff (prob (fun _ ↦ p))| ≤ mass (prob (fun _ ↦ p)) := by
  apply ENNReal.ofReal_le_ofReal
  rw [diff,abs_sub_le_iff]
  have nonneg (b : Bool) : 0 ≤ prob (fun _ ↦ p) b := measureReal_nonneg
  exact ⟨(sub_le_self _ (nonneg false)).trans (le_max_left ..),
    (sub_le_self _ (nonneg true)).trans (le_max_right ..)⟩

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
  [MeasurableSpace P.Coins] in
theorem real_endpoint (b : Bool) (v : Coins (Draw P m q h) (Bits n))
    (inj : Function.Injective (table v.1)) : RealLog q hh k (Endpoint.run D f B k b v) :=
  .mk K e f v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj

theorem mass_le_of_sub (sub : ∀ t, RealLog q hh k t → p t → r t) :
    mass (prob (fun _ ↦ p)) ≤ mass (prob (fun _ ↦ r)) + ε := by
  have le (b : Bool) : prob (fun _ ↦ p) b ≤ prob (fun _ ↦ r) b + (ε).toReal :=
    union_le hh K e f k A S _ _ b fun v inj ↦
      sub _ (real_endpoint hh K e f k A limit room b v inj)
  have both := max_le ((le true).trans (add_le_add_left
    (le_max_left _ (prob (fun _ ↦ r) false)) _)) ((le false).trans (add_le_add_left
    (le_max_right (prob (fun _ ↦ r) true) _) _))
  exact (ENNReal.ofReal_le_ofReal both).trans (ENNReal.ofReal_add_le.trans
    (add_le_add le_rfl ENNReal.ofReal_toReal_le))

theorem signed_of_eq (same : ∀ t, RealLog q hh k t → (p t ↔ r t)) :
    ENNReal.ofReal |diff (prob (fun _ ↦ r)) - diff (prob (fun _ ↦ p))| ≤ ε + ε :=
  error_of_iff hh K e f k A S _ _ fun b v inj ↦
    same _ (real_endpoint hh K e f k A limit room b v inj)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
