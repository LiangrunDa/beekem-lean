module

public import Proofs.BeeKEM.Security.Target
public import Proofs.BeeKEM.Security.Observable

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller

open MeasureTheory IdealSecret SingleChallenge

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (D : Controller U Ω S R P n) {w v : Nat → Bool} {x y : Coins Ω (Bits n)}

theorem activeFrom_prefix (k i j : Nat) (s : State U S) (a : Strategy U (Reply n R))
    (past : Before i x y) (same : ∀ l < i, w l = v l) :
    D.activeFrom k x w i j s a = D.activeFrom k y v i j s a := by
  induction a generalizing j s with
  | stop => rfl
  | ask r next ih =>
    rw [activeFrom, activeFrom]
    split
    · rename_i later
      have bits : (if r.cost = 0 then none else some (w j)) =
          (if r.cost = 0 then none else some (v j)) := by
        split
        · rfl
        · rw [same j (by omega)]
      have step : D.transition k x s j r (w j) = D.transition k y s j r (v j) := by
        unfold transition
        rw [bits]
        exact call_before D.source _ _ _ _ past later
      dsimp only
      rw [step]
      apply ih
    · rfl

theorem active_prefix (A : Game.Player U (Reply n R)) (k i : Nat)
    (past : Before i x y) (same : ∀ l < i, w l = v l) :
    D.active A k w i x = D.active A k v i y := by
  have init : D.source.game.init k x = D.source.game.init k y := by
    simp only [Source.game, past.1]
  dsimp only [active]
  rw [init]
  exact D.activeFrom_prefix _ _ _ _ _ past same

theorem active_past (A : Game.Player U (Reply n R)) (k : Nat) (w : Nat → Bool) (i : Nat) :
    Past i {ω | D.active A k w i ω = true} := by
  intro u t h
  simp only [Set.mem_ofPred_eq, D.active_prefix A k i h (w := w) (v := w) (fun _ _ ↦ rfl)]

theorem active_world (A : Game.Player U (Reply n R)) (c k i : Nat)
    (b d : Bool) (ω : Coins Ω (Bits n)) :
    D.active A k (world c i b) i ω = D.active A k (world c i d) i ω :=
  D.active_prefix _ _ _ ⟨rfl, fun _ _ ↦ rfl⟩ (fun _ h ↦ by simp [world, h])

def activeEvent (A : Game.Player U (Reply n R)) (c k i : Nat) (b : Bool) :
    Set (Coins Ω (Bits n)) :=
  Batch.event D.source.game A c k i b ∩ {ω | D.active A k (world c i b) i ω = true}

theorem inactive_event_eq (A : Game.Player U (Reply n R)) (c k i : Nat) :
    Batch.event D.source.game A c k i true \ {ω | D.active A k (world c i true) i ω = true} =
    Batch.event D.source.game A c k i false \ {ω | D.active A k (world c i false) i ω = true} := by
  ext ω
  have act := D.active_world A c k i true false ω
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, ← act]
  cases h : D.active A k (world c i true) i ω with
  | true => simp
  | false =>
    have same := inactive_eq (v := world c i false) h (fun j ne ↦ by simp [world, ne])
    simp only [Batch.event, Set.mem_ofPred_eq, same]

section Laws

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem measurable_active (A : Game.Player U (Reply n R)) (k : Nat) (w : Nat → Bool) (i : Nat) :
    MeasurableSet {ω | D.active A k w i ω = true} :=
  (D.active_past A k w i).measurableSet

theorem active_measurable (A : Game.Player U (Reply n R)) (k : Nat) (w : Nat → Bool) (i : Nat) :
    Measurable (D.active A k w i) :=
  measurable_to_bool (D.measurable_active A k w i)

theorem measurable_activeEvent (A : Game.Player U (Reply n R)) (c k i : Nat) (b : Bool) :
    MeasurableSet (D.activeEvent A c k i b) :=
  (D.source.measurable_accept A k (world c i b) true).inter
    (D.measurable_active A k (world c i b) i)

theorem active_independent (μ : Measure Ω) (A : Game.Player U (Reply n R))
    (k : Nat) (w : Nat → Bool) (i : Nat) (B : Set (Bits n)) :
    law μ (uniform n) ({ω | D.active A k w i ω = true} ∩ {ω | ω.2 i ∈ B}) =
      law μ (uniform n) {ω | D.active A k w i ω = true} * uniform n B :=
  independent μ (uniform n) (D.measurable_active A k w i) (D.active_past A k w i)
    (Set.to_countable B).measurableSet

theorem active_uniform (μ : Measure Ω) (A : Game.Player U (Reply n R))
    (k : Nat) (w : Nat → Bool) (i : Nat) (z : Bits n) :
    law μ (uniform n) ({ω | D.active A k w i ω = true} ∩ {ω | ω.2 i = z}) =
      law μ (uniform n) {ω | D.active A k w i ω = true} * (1 / 2 ^ n) :=
  past_singleton μ (D.measurable_active A k w i) (D.active_past A k w i) z

theorem active_uniform_real (μ : Measure Ω) (A : Game.Player U (Reply n R))
    (k : Nat) (w : Nat → Bool) (i : Nat) (z : Bits n) :
    (law μ (uniform n)).real ({ω | D.active A k w i ω = true} ∩ {ω | ω.2 i = z}) =
      (law μ (uniform n)).real {ω | D.active A k w i ω = true} * (1 / 2 ^ n) := by
  simp [measureReal_def, D.active_uniform]

theorem active_target_uniform (μ : Measure Ω) (A : Game.Player U (Reply n R))
    (k : Nat) (w : Nat → Bool) (i : Nat) (test : Option (Query U) → Prop) (z : Bits n) :
    let E := {ω | D.active A k w i ω = true ∧ test (target i (D.source.game.run A k w ω))}
    law μ (uniform n) (E ∩ {ω | ω.2 i = z}) = law μ (uniform n) E * (1 / 2 ^ n) := by
  have past : Past i
      {ω | D.active A k w i ω = true ∧ test (target i (D.source.game.run A k w ω))} :=
    fun u t h ↦ and_congr (D.active_past A k w i u t h) (target_past D.source A k i w test u t h)
  exact past_singleton μ past.measurableSet past z

theorem event_sub_active (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ]
    (A : Game.Player U (Reply n R)) (c k i : Nat) :
    μ.real (Batch.event D.source.game A c k i true) -
      μ.real (Batch.event D.source.game A c k i false) =
    μ.real (D.activeEvent A c k i true) - μ.real (D.activeEvent A c k i false) := by
  have split (b : Bool) :
      μ.real (Batch.event D.source.game A c k i b) =
        μ.real (D.activeEvent A c k i b) +
        μ.real (Batch.event D.source.game A c k i b \ {ω | D.active A k (world c i b) i ω = true}) :=
    (measureReal_inter_add_sdiff (D.measurable_active A k (world c i b) i)).symm
  rw [split true, split false, D.inactive_event_eq, add_sub_add_right_eq_sub]

theorem single_sub_active (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ]
    (A : Game.Player U (Reply n R)) (c k i : Nat) :
    Hybrid.single (D.source.game.cutOutput μ A c k) i true -
      Hybrid.single (D.source.game.cutOutput μ A c k) i false =
    μ.real (D.activeEvent A c k i true) - μ.real (D.activeEvent A c k i false) :=
  D.event_sub_active μ A c k i

end Laws

section Sums

variable [MeasurableSpace Ω] {D} {A : Game.Player U (Reply n R)} {k c l : Nat}

theorem event_sum (μ : Measure (Coins Ω (Bits n)))
    (budget : D.source.game.Budget A c l) (hk : 1 ≤ k) :
    D.source.game.outputProb μ A k true (fun _ ↦ true) -
      D.source.game.outputProb μ A k true (fun _ ↦ false) =
    ∑ i ∈ Finset.range c, (μ.real (Batch.event D.source.game A c k i true) -
      μ.real (Batch.event D.source.game A c k i false)) := by
  let F := D.source.game.cutOutput μ A c k
  have limit : Hybrid.Limited F c := Game.cut_limited
  rw [← Game.cut_constant budget hk, ← Game.cut_constant budget hk false]
  change F (fun _ ↦ true) - F (fun _ ↦ false) = _
  rw [← Hybrid.mixed_first F, ← limit.last, ← Finset.sum_range_sub' (Hybrid.mixed F) c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Hybrid.single_true, ← Hybrid.single_false]
  rfl

theorem ki_all_rejected_ae (μ : Measure (Coins Ω (Bits n)))
    (budget : D.source.game.Budget A c l) (hk : 1 ≤ k)
    (rejected : ∀ i < c, ∀ᵐ ω ∂μ, D.active A k (world c i true) i ω = false) :
    D.source.game.ki μ A k = 0 := by
  rw [Game.ki, event_sum μ budget hk, abs_eq_zero]
  refine Finset.sum_eq_zero fun i hi ↦ sub_eq_zero.mpr (measureReal_congr ?_)
  apply (rejected i (Finset.mem_range.mp hi)).mono
  intro ω no
  have same := inactive_eq (v := world c i false) no (fun j ne ↦ by simp [world, ne])
  simp only [Batch.event, Set.mem_ofPred_eq, same]

theorem ki_active_sum [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ]
    (budget : D.source.game.Budget A c l) (hk : 1 ≤ k) :
    D.source.game.ki μ A k =
      |∑ i ∈ Finset.range c, (μ.real (D.activeEvent A c k i true) -
        μ.real (D.activeEvent A c k i false))| := by
  rw [Game.ki, event_sum μ budget hk]
  exact congrArg abs (Finset.sum_congr rfl fun i _ ↦ D.event_sub_active μ A c k i)

end Sums

section Rejection

variable {D} {A : Game.Player U (Reply n R)} {k j : Nat} {ω : Coins Ω (Bits n)}

theorem execute_all_rejected {s : State U S} {a : Strategy U (Reply n R)}
    (no : ∀ i, j ≤ i → D.activeFrom k ω w i j s a = false) (v : Nat → Bool) :
    D.source.game.execute k ω w j (s, j) a = D.source.game.execute k ω v j (s, j) a := by
  induction a generalizing j s with
  | stop => rfl
  | ask r next ih =>
    let ans := D.transition k ω s j r (w j)
    have first : D.transition k ω s j r (v j) = ans := by
      by_cases hz : r.cost = 0
      · simp only [ans, transition, hz, ite_true]
      · have empty := no j le_rfl
        rw [activeFrom, ite_eq_right (show ¬ j + r.cost ≤ j by omega)] at empty
        exact D.transition_inert k ω s j empty _ _
    have rest : ∀ i, j + r.cost ≤ i →
        D.activeFrom k ω w i (j + r.cost) ans.state.1 (next ans.reply) = false := by
      intro i hi
      have empty := no i (by omega)
      rw [activeFrom, ite_eq_left hi] at empty
      exact empty
    have tail := ih ans.reply rest
    have adv : ans.state.2 = j + r.cost := D.transition_cursor _ _ _ _ _ _
    have eq : (ans.state.1, j + r.cost) = ans.state := by rw [← adv]
    rw [eq] at tail
    dsimp only [Game.execute]
    unfold transition at first
    rw [first]
    exact congrArg (fun t : Transcript U ↦ t.record r ans) tail

theorem ki_rejected_real_ae [MeasurableSpace Ω] (μ : Measure (Coins Ω (Bits n)))
    (rejected : ∀ i, ∀ᵐ ω ∂μ, D.active A k (fun _ ↦ true) i ω = false) :
    D.source.game.ki μ A k = 0 := by
  apply Game.ki_eq_zero_iff.mpr
  apply measureReal_congr
  apply (ae_all_iff.mpr rejected).mono
  intro x all
  have change : D.source.game.run A k (fun _ ↦ true) x = D.source.game.run A k (fun _ ↦ false) x :=
    execute_all_rejected (j := 0) (fun i _ ↦ all i) (fun _ ↦ false)
  simp only [Set.mem_ofPred_eq, change]

end Rejection
end Proofs.BeeKEM.Security.Controller
