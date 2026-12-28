module

public import Proofs.BeeKEM.Security.PhaseLearningTeachSeen
public import Proofs.BeeKEM.Security.PhaseLearningCriterion

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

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

def Guards (s : Fin (w^t)) (serve : (Fin t → Trace m) → Trace m → Prop)
    (bad : Set Ω) : Prop :=
  ∀ᵐ ω ∂ν, ω ∉ bad → serve (list Y s) (τ ω) → ∀ y,
    Game.Accept k true (τ (ω.1,y)) → (V s.val ω.1).Qualifies k (τ (ω.1,y))

def Learns (t : Nat) (a b : ℝ) : Prop :=
  ∃ (serve : (Fin t → Trace m) → Trace m → Prop) (D : Nat) (bad : Fin (w^t) → Set Ω),
    Limit Set.univ serve D ∧ (D : ℝ) ≤ a ∧ mean (fun s ↦ (ν).real (bad s)) ≤ b ∧
      ∀ s, Guards k G f A S Y V s serve (bad s)

variable {k G f A S Y V} {a b : ℝ}
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem Guards.risk {s : Fin (w^t)} {serve : (Fin t → Trace m) → Trace m → Prop}
    {bad : Set Ω} (ok : Guards k G f A S Y V s serve bad) :
    Profile.error (V s.val) k G f A S ≤
      (ν).real bad + (ν).real {ω | τ ω ∈ Set.univ ∧ ¬serve (list Y s) (τ ω)} := by
  let E := {x : Draw P m q h | ∃ y, Game.Accept k true (τ (x,y)) ∧
    ¬(V s.val x).Qualifies k (τ (x,y))}
  have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  change (μ).real E ≤ _
  rw [← first.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet]
  refine le_trans ?_ (measureReal_union_le _ _)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  refine ok.mono fun ω h x ↦ ?_
  by_cases fail : ω ∈ bad
  · exact Or.inl fail
  obtain ⟨y,score,miss⟩ := x
  exact Or.inr ⟨Set.mem_univ _, fun yes ↦ miss (h fail yes y score)⟩

theorem Learns.risk (ok : Learns k G f A S Y V t a b)
    (pos : 0 < w) (lawful : Matched ν τ Y) :
    mean (fun s : Fin (w^t) ↦ Profile.error (V s.val) k G f A S) ≤
      b + a / ((t+1 : Nat) : ℝ) := by
  obtain ⟨serve,D,bad,lim,coef,tail,act⟩ := ok
  refine (Common.Sample.mean_le (fun s ↦ (act s).risk)).trans ?_
  rw [Common.Sample.mean_add]
  exact add_le_add tail ((lim.held_out pos lawful).trans
    (div_le_div_of_nonneg_right coef (Nat.cast_nonneg _)))

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
