module

public import Proofs.BeeKEM.Security.PhaseLearningSupport
public import Proofs.BeeKEM.Security.CommonPackProfileBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack.Keyed (Policy)
open Pack.Block (ideal)

variable {P : Suite} {n m q h k w L t : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (R : Options P m q h w) (k : Nat)
    (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (S : Sources P Unit)

local notation "Ω" => Coins (Draw P m q h) (Bits n)
local notation "X" => Draw P m q h
local notation "μ" => draws S m q h
local notation "ν" => law μ (uniform n)
local notation "run" => ideal k G f A

def hit (ω : Ω) (j : Fin w) : Prop := covers R k ω.1 (run ω) j

def robust (x : X) (j : Fin w) : Prop :=
  ∀ y, Game.Accept k true (run (x,y)) → hit R k G f A (x,y) j

def Eligible (test : Bool) (L : Nat) (a b : ℝ) : Prop :=
  if test then
    Supports ν Set.univ (hit R k G f A) L a b
  else
    Supports μ Set.univ (robust R k G f A) L a b ∨
      ∃ (d : Nat) (c u : ℝ),
        (∀ᵐ x ∂μ, Public.Branching (A (Derived.tags x)) d) ∧ d * c ≤ a ∧ d * u ≤ b ∧
        Supports ν {ω | Game.Accept k true (run ω)} (hit R k G f A) L c u

variable (pw : 0 < w) (pt : 0 < t)
local notation "V" => fun i ↦ Policy.profile (family R pw pt i)

noncomputable def charge (test : Bool) (i : Nat) : ℝ :=
  if test then Pack.Profile.missed (V i) k G f A S else Pack.Profile.error (V i) k G f A S

variable {R k G f A S} {a b : ℝ}
include pw pt

theorem missed (ok : Supports ν Set.univ (hit R k G f A) L a b) :
    mean (fun s : Fin (w^t) ↦ Pack.Profile.missed (V s.val) k G f A S) ≤
      b + L * a / ((t+1 : Nat) : ℝ) := by
  apply ok.bound pw
  intro s ω outside
  refine ⟨Set.mem_univ _,fun j yes ↦ outside ?_⟩
  exact (qualifies R pw pt k _ _ s).mpr ⟨j,yes⟩

theorem scored (ok : Supports ν {ω | Game.Accept k true (run ω)} (hit R k G f A) L a b) :
    mean (fun s : Fin (w^t) ↦ Pack.Profile.scored (V s.val) k G f A S) ≤
      b + L * a / ((t+1 : Nat) : ℝ) := by
  apply ok.bound pw
  intro s ω outside
  refine ⟨outside.1,fun j yes ↦ outside.2 ?_⟩
  exact (qualifies R pw pt k _ _ s).mpr ⟨j,yes⟩

theorem risk (ok : Supports μ Set.univ (robust R k G f A) L a b) :
    mean (fun s : Fin (w^t) ↦ Pack.Profile.error (V s.val) k G f A S) ≤
      b + L * a / ((t+1 : Nat) : ℝ) := by
  apply ok.bound pw
  rintro s x ⟨y,score,outside⟩
  refine ⟨Set.mem_univ _,fun j yes ↦ outside ?_⟩
  exact (qualifies R pw pt k _ _ s).mpr ⟨j,yes y score⟩

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem Eligible.bound {test : Bool} (ok : Eligible R k G f A S test L a b) :
    mean (fun s : Fin (w^t) ↦ charge R k G f A S pw pt test s.val) ≤
      b + L * a / ((t+1 : Nat) : ℝ) := by
  cases test
  · rcases (show Supports μ Set.univ (robust R k G f A) L a b ∨ _ from ok) with
      direct | ⟨d,c,u,limit,coeff,base,hit⟩
    · exact risk pw pt direct
    have le := Common.Sample.mean_le (u := w^t) fun s ↦
      Pack.Profile.fan (V s.val) f A S k G limit
    rw [mean_scale] at le
    refine (le.trans (mul_le_mul_of_nonneg_left (scored pw pt hit) (Nat.cast_nonneg _))).trans ?_
    rw [mul_add, ← mul_div_assoc, mul_left_comm (d : ℝ) (L : ℝ) c]
    exact add_le_add base (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · exact missed pw pt ok

end Proofs.BeeKEM.Security.Live.Phase.Learning
