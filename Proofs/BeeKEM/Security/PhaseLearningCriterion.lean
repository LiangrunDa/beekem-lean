module

public import Proofs.BeeKEM.Security.PhaseLearningPacking
public import Proofs.BeeKEM.Security.PhaseLearningLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

namespace HeldOut

open Pack (Profile)
open Pack.Block (ideal)

variable {P : Suite} {m q h k n w t B : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

abbrev Trace (m : Nat) := Transcript (User m)

def need (k : Nat) (test : Bool) : Set (Trace m) :=
  {v | test = true ∨ Game.Accept k true v}

local notation "ν" => law (draws S m q h) (uniform n)
local notation "τ" => ideal k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

def Criterion (test : Bool) (serve : (Fin t → Trace m) → Trace m → Prop)
    (a b : ℝ) : Prop :=
  ∃ (good : Set (Trace m)) (D d : Nat),
    Limit good serve D ∧
    (if test then d = 1 else ∀ᵐ x ∂draws S m q h, Public.Branching (A (Derived.tags x)) d) ∧
    (d : ℝ) * D ≤ a ∧ d * (ν).real (τ ⁻¹' (need k test \ good)) ≤ b

def Implements (serve : (Fin t → Trace m) → Trace m → Prop)
    (Y : Fin w → Trace m) (V : Nat → Profile P m q h B) : Prop :=
  ∀ (s : Fin (w^t)) (ω : Ω), serve (list Y s) (τ ω) →
    (V s.val ω.1).Qualifies k (τ ω)

noncomputable def fee (test : Bool) (V : Nat → Profile P m q h B) (i : Nat) : ℝ :=
  if test then Profile.missed (V i) k G f A S else Profile.error (V i) k G f A S

variable {k G f A S} {a b : ℝ} {test : Bool} {serve : (Fin t → Trace m) → Trace m → Prop}
    {Y : Fin w → Trace m} {V : Nat → Profile P m q h B}

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem Criterion.bound (cert : Criterion k G f A S test serve a b)
    (pos : 0 < w) (lawful : Matched ν τ Y) (ok : Implements k G f A serve Y V) :
    mean (fun s : Fin (w^t) ↦ fee k G f A S test V s.val) ≤
      b + a / ((t+1 : Nat) : ℝ) := by
  obtain ⟨good,D,d,lim,factor,coef,tail⟩ := cert
  let E := fun s : Fin (w^t) ↦ {ω : Ω | τ ω ∈ need k test ∧
    ¬(V s.val ω.1).Qualifies k (τ ω)}
  have le := lim.bound pos lawful (goal := need k test) E fun s ω h ↦
    ⟨h.1,fun yes ↦ h.2 (ok s ω yes)⟩
  have up : mean (fun s : Fin (w^t) ↦ fee k G f A S test V s.val) ≤
      d * mean (fun s ↦ (ν).real (E s)) := by
    rw [← mean_scale]
    apply Common.Sample.mean_le
    intro s
    cases test
    · have h : ∀ᵐ x ∂draws S m q h, Public.Branching (A (Derived.tags x)) d := factor
      simpa only [fee, E, need, Profile.scored, Set.mem_ofPred_eq,Bool.false_eq_true,
        false_or,↓reduceIte] using Profile.fan (V s.val) f A S k G h
    · have one : d = 1 := factor
      simp only [fee, E, need, Profile.missed, Set.mem_ofPred_eq, true_or, true_and,↓reduceIte,
        one,Nat.cast_one,one_mul,le_refl]
  refine (up.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))).trans ?_
  rw [mul_add, ← mul_div_assoc]
  exact add_le_add tail (div_le_div_of_nonneg_right coef (Nat.cast_nonneg _))

end HeldOut

end Proofs.BeeKEM.Security.Live.Phase.Learning
