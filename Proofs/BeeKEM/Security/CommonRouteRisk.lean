module

public import Proofs.BeeKEM.Security.CommonRouteWeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (R : Branch P m q h X) (J : X → Design m q k L M)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

def exposed : Set (Draw P m q h) := {x | ∃ y, (x,y) ∈ reject R J D f A false}

theorem exposed_iff (x : Draw P m q h) :
    x ∉ exposed R J D f A ↔ ∀ y,
      let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
      Game.Accept k true t → (J (R x)).ok t = true := by
  constructor
  · intro no y t yes
    exact Bool.eq_true_of_not_eq_false fun bad ↦ no ⟨y, yes, bad⟩
  · rintro good ⟨y, yes, bad⟩
    exact Bool.false_ne_true (bad.symm.trans (good y yes))

theorem preimage (b : Bool) : reject R J D f A b ⊆ Prod.fst ⁻¹' exposed R J D f A := by
  intro ω hit
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  obtain ⟨t,same⟩ := Residual.realized D f B k ω.1 ω.2 (fun _ ↦ b)
  change Residual.outside (J (R ω.1)).ok k
    (Public.visible ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) (ω.1,ω.2))) at hit
  rw [same] at hit
  exact ⟨t,hit⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def risk : ℝ := (draws S m q h).real (exposed R J D f A)

theorem risk_zero_iff : risk R J D f A S = 0 ↔ Full R J D f A S := by
  rw [risk, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  exact Filter.eventually_congr (Filter.Eventually.of_forall (exposed_iff R J D f A))

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem missed_le (b : Bool) : missed R J D f A S b ≤ risk R J D f A S := by
  let μ := draws S m q h
  let ν := law μ (uniform n)
  let E := exposed R J D f A
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have eq : ν (Prod.fst ⁻¹' E) = μ E :=
    fst.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet
  exact (measureReal_mono (μ := ν) (preimage R J D f A b)).trans
    (le_of_eq (congrArg ENNReal.toReal eq))

theorem gap_le (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) :
    |gap R J S A hh K e f| ≤ risk R J (generate m q h hh K e) f A S := by
  let D' := generate m q h hh K e
  have pos (b) : 0 ≤ missed R J D' f A S b := measureReal_nonneg
  rw [gap, diff, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (pos _)).trans (missed_le _ _ _ _ _ _ _),
    (sub_le_self _ (pos _)).trans (missed_le _ _ _ _ _ _ _)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
