module

public import Proofs.BeeKEM.Security.PhaseLearningJointBounds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

local notation "ν" => law (draws S m q h) (uniform n)
local notation "τ" => run k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

variable (V : Profile P m q h B)

def omitted (b : Bool) : Set Ω :=
  {ω | Game.Accept k true (τ ω b) ∧ ¬(V ω.1).Qualifies k (τ ω b)}

noncomputable def balance : ℝ := diff fun b ↦ (ν).real (omitted k G f A V b)

theorem balance_le : |balance k G f A S V| ≤ risk k G f A S V := by
  have le (b : Bool) : (ν).real (omitted k G f A V b) ≤ risk k G f A S V :=
    measureReal_mono fun _ bad ↦ ⟨b,bad⟩
  rw [balance,diff,abs_sub_le_iff]
  exact ⟨(sub_le_self _ measureReal_nonneg).trans (le true),
    (sub_le_self _ measureReal_nonneg).trans (le false)⟩

variable {k} {X : Type} {L M : Nat}
    (R : Route.Branch P m q h X) (J : X → Design m q k L M)
    (fit : ∀ x u, (V x).Qualifies k u ↔ (J (R x)).ok u = true)
include fit

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem omitted_eq (b : Bool) : omitted k G f A V b = Route.reject R J G f A b := by
  ext ω
  change (_ ∧ ¬(V ω.1).Qualifies k (τ ω b)) ↔ (_ ∧ (J (R ω.1)).ok (τ ω b) = false)
  rw [fit,Bool.not_eq_true]
  rfl

theorem balance_eq {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n} :
    balance k (generate m q h hh K e) f A S V = Route.gap R J S A hh K e f := by
  unfold balance
  simp only [omitted_eq _ _ _ _ _ _ fit]
  rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
