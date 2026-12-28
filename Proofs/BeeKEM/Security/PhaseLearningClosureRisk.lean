module

public import Proofs.BeeKEM.Security.PhaseLearningClosureFeasible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open HeldOut (Trace)
open Pack (Profile)
open Pack.Block (ideal)

variable {P : Suite} {m q h k n w t B : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

variable (Y : Fin w → Trace m) (V : Nat → Profile P m q h B)
local notation "μ" => draws S m q h
local notation "ν" => law μ (uniform n)
local notation "τ" => ideal k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

open Pack.Keyed (Policy)

variable {W : Nat} (C : Plan m q B W)

def Regular (b : ℝ) : Prop :=
  Fixed C ∧ ∃ (pool : Set (Trace m)) (bad : Set Ω),
    Feasible C k pool ∧ (ν).real bad ≤ b ∧ ∀ᵐ ω ∂ν, ω ∉ bad →
      τ ω ∈ pool ∧ ∀ y, Steady q (τ ω) (τ (ω.1,y)) ∧
        (Game.Accept k true (τ (ω.1,y)) → τ (ω.1,y) ∈ pool)

variable {k G f A S Y C} {b : ℝ}

def train (C : Plan m q B W) (Y : Fin w → Trace m) (pw : 0 < w)
    (t i : Nat) : Policy P m q h B :=
  learn P h C fun j ↦ Y (select pw t i j)

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem train_eq (pw : 0 < w) (s : Fin (w^t)) :
    train (P := P) (h := h) C Y pw t s.val = learn P h C (list Y s) := by
  rw [train,select_eq pw]
  rfl

theorem Regular.learns (ok : Regular k G f A S C b)
    (pw : 0 < w) (lawful : Matched ν τ Y) (t : Nat) :
    Learns k G f A S Y (fun i ↦ Policy.profile (fun _ ↦ train C Y pw t i))
      t (capacity m q B W) (((t+1 : Nat) : ℝ) * b) := by
  obtain ⟨group,pool,bad,model,price,good⟩ := ok
  have clean : (ν).real (τ ⁻¹' poolᶜ) ≤ b := by
    refine le_trans ?_ price
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    exact good.mono fun ω h outside ↦ by_contra fun ok ↦ outside (h ok).1
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  refine Learns.of_examples pw lawful price clean (limit C t) le_rfl ?_
  intro s clean
  refine good.mono fun ω yes inlier seen y score ↦ ?_
  simp only [train_eq pw s]
  have h := (yes inlier).2 y
  exact model.qualifies clean seen h.1 group (h.2 score) score ω.1

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem Regular.bound (ok : Regular k G f A S C b)
    (pw : 0 < w) (lawful : Matched ν τ Y) (t : Nat) :
    mean (fun i : Fin (w^t) ↦
      Profile.error (Policy.profile (fun _ ↦ train C Y pw t i.val)) k G f A S) ≤
        ((t+1 : Nat) : ℝ) * b + capacity m q B W / ((t+1 : Nat) : ℝ) :=
  (ok.learns pw lawful t).risk pw lawful

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure
