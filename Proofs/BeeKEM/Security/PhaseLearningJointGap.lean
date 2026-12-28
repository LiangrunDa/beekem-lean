module

public import Proofs.BeeKEM.Security.PhaseLearningJointPlan
public import Proofs.BeeKEM.Security.CommonKeyedBound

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

def failure (x : Draw P m q h) (v : Pair m) : Prop :=
  ∃ b, Game.Accept k true (v b) ∧ ¬(V x).Qualifies k (v b)

noncomputable def risk : ℝ := (ν).real {ω | failure k V ω.1 (τ ω)}

variable {k} {X : Type} {L M : Nat}
    (R : Route.Branch P m q h X) (J : X → Design m q k L M)
    (fit : ∀ x u, (V x).Qualifies k u ↔ (J (R x)).ok u = true)
include fit

theorem side_le (b : Bool) :
    Route.missed R J G f A S b ≤ risk k G f A S V := by
  refine measureReal_mono ?_
  intro ω bad
  refine ⟨b,bad.1,fun hit ↦ ?_⟩
  exact Bool.false_ne_true (bad.2.symm.trans ((fit ω.1 _).mp hit))

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}

theorem gap_le : |Route.gap R J S A hh K e f| ≤
    risk k (generate m q h hh K e) f A S V := by
  have pos (b) : 0 ≤ Route.missed R J (generate m q h hh K e) f A S b := measureReal_nonneg
  rw [Route.gap,diff,abs_sub_le_iff]
  exact ⟨(sub_le_self _ (pos _)).trans (side_le _ f A S V R J fit _),
    (sub_le_self _ (pos _)).trans (side_le _ f A S V R J fit _)⟩

theorem bounds {a d c r u : ℝ} (prior : Bounds a d c r u)
    (signed : a = Route.gap R J S A hh K e f + d) :
    Bounds a d c (risk k (generate m q h hh K e) f A S V) u := by
  refine ⟨?_,prior.lower,prior.upper⟩
  rw [signed,add_sub_cancel_right]
  exact gap_le f A S V R J fit

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
