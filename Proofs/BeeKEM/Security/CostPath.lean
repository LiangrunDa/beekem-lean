module

public import Proofs.BeeKEM.Security.CostPathOutput
public import Proofs.BeeKEM.Security.CostPathScope

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Path

open MeasureTheory IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch Batch.Path

variable {U Ω W : Type} [DecidableEq U] {P : Suite} {n q h R L : Nat}
    (D : Live.Data U Ω P n) (A : Game.Player U (Exposed.AnswerTo U P n)) (k : Nat)
    (fill : P.SK) (M : Live.Simulator U P W n q h)

def render (w : W) (pk top : P.PK) (vs : Fin h → Version P) (z : Bits n) : Tick Bool :=
  let s := M w pk top vs
  let outcome := Exposed.program s.machine A k s.index s.coins s.other z
  ⟨outcome.value, outcome.steps + 2⟩

def viewer : Viewer (D.replay A k fill M).delivery where
  run := render A k M
  correct w pk top vs z := by
    simp only [render, Scope.render_value _ _ _ (D.encode fill), Replay.delivery,
      Live.Data.replay]
    cases (M w pk top vs).resume k A (D.encode fill) <;> rfl

def viewBound (q : Nat) := Exposed.programBound q + 2

theorem viewer_bound (queries : Game.QueryBound A q) :
    Bounded (viewer D A k fill M) (viewBound q) :=
  fun _ _ _ _ _ ↦ Nat.add_le_add_right (Exposed.program_steps _ queries _ _ _ _ _) 2

def timeBound (h R q u : Nat) := runBound h R (viewBound q) * u

theorem time_poly {h R q u : Nat → Nat} (hh : PolyBound h) (hr : PolyBound R)
    (hq : PolyBound q) (hu : PolyBound u) : PolyBound (fun z ↦ timeBound (h z) (R z) (q z) (u z)) :=
  (run_poly hh hr ((Exposed.program_poly hq).add (PolyBound.const 2))).mul hu

theorem time_mono (le : h ≤ L) (R q u : Nat) : timeBound h R q u ≤ timeBound L R q u := by
  unfold timeBound runBound programBound common arrayBound
  gcongr

def Within {E : Delivery P W n h} (V : Viewer E) (width : Fin h → Nat) (u bound : Nat) : Prop :=
  (∀ b (x : Random P W n width), (run (hkrAt V) b x).steps * u ≤ bound) ∧
  (∀ b (x : Random P W n width), (run (cpaAt V) b x).steps * u ≤ bound) ∧
  (∀ x : Output P W n width, (output V x).steps * u ≤ bound)

theorem within (width : Fin h → Nat) (queries : Game.QueryBound A q)
    (height : h ≤ L) (limit : ∀ j, width j ≤ R) (u : Nat) :
    Within (viewer D A k fill M) width u (timeBound L R q u) := by
  have observed := viewer_bound D A k fill M queries
  have upper := time_mono height R q u
  exact ⟨fun b x ↦ (Nat.mul_le_mul_right _ (hkr_steps observed limit b x)).trans upper,
    fun b x ↦ (Nat.mul_le_mul_right _ (cpa_run_steps observed limit b x)).trans upper,
    fun x ↦ (Nat.mul_le_mul_right _ (output_steps observed limit x)).trans upper⟩

theorem uniform_time {q H R u : Nat → Nat}
    (hq : PolyBound q) (hh : PolyBound H) (hr : PolyBound R) (hu : PolyBound u) :
    ∃ bound, PolyBound bound ∧ ∀ z {U Ω W : Type} [DecidableEq U] {P : Suite} {n h : Nat}
      (D : Live.Data U Ω P n) (A : Game.Player U (Exposed.AnswerTo U P n)) k fill
      (M : Live.Simulator U P W n (q z) h) (width : Fin h → Nat),
      Game.QueryBound A (q z) → h ≤ H z → (∀ j, width j ≤ R z) →
      Within (viewer D A k fill M) width (u z) (bound z) :=
  ⟨_, time_poly hh hr hq hu, fun z _ _ _ _ _ _ _ D A k fill M width hA le lim ↦
    within D A k fill M width hA le lim (u z)⟩

section Bound

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {width : Fin h → Nat} {S : Batch.Path.Sources P W}

noncomputable def score {E : Delivery P W n h} (V : Viewer E)
    (width : Fin h → Nat) (S : Batch.Path.Sources P W) : ℝ :=
  let m := (Averaging.draw 1 h).prod (S.samples n width)
  let hk := fun b ↦ m.real {x | (run (hkrAt V) b x).value = true}
  let se := fun b ↦ m.real {x | (run (cpaAt V) b x).value = true}
  let root := fun b ↦ (publicLaw S E width b).real {x | (output V x).value = true}
  2 * (h : ℝ) * (|diff hk| + |diff se|) + |diff root|

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem score_eq {E : Delivery P W n h} (V : Viewer E)
    (width : Fin h → Nat) (S : Batch.Path.Sources P W) :
    score V width S = E.expense width S := by
  simp only [score, diff, hkr_law, cpa_law, output_law]
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} [Countable Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure μ] (C : Coupling μ S n q width)

theorem path_bound (queries : Game.QueryBound A q) :
    D.controller.source.game.ki (SingleChallenge.law μ (uniform n)) A k ≤ (q : ℝ) *
      (score (viewer D A k fill M) width S + 2 * D.mismatch A k fill M C) := by
  rw [score_eq]
  exact D.path_bound A k fill M C queries

theorem exact_path_bound (queries : Game.QueryBound A q)
    (same : ∀ᵐ x ∂C.joint, D.Fits A k fill M (C.left x) (C.right x)) :
    D.controller.source.game.ki (SingleChallenge.law μ (uniform n)) A k ≤ (q : ℝ) *
      score (viewer D A k fill M) width S := by
  rw [score_eq]
  exact D.exact_path_bound A k fill M C queries same

end Bound

end Proofs.BeeKEM.Security.Cost.Path
