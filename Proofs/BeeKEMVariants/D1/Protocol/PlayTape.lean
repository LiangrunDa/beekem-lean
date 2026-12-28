module

public import Proofs.BeeKEM.Security.ScoreIdentity
public import Proofs.BeeKEM.Security.LotteryCostDraw
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

namespace BeeKEMVariants.Dynamic.Play.Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Live.Wide.Select.Lottery.AddressSampler (finite finite_prod)
open MeasureTheory Finset
open scoped BigOperators Classical ENNReal

variable {U X Y Z S R : Type}

def attach (x : X) (a : Answer S R) : Answer S (X × R) :=
  ⟨a.state, (x, a.reply), a.op, a.seen, a.autoWin⟩

def game (G : X → Y → Game U Z S R) (graph : S → DAG) : Game U (X × Z × Y) S (X × R) where
  init k a :=
    let s := (G a.1 a.2.2).init k a.2.1
    (s.1, a.1, s.2)
  graph := graph
  call k a s r b := attach a.1 ((G a.1 a.2.2).call k a.2.1 s r b)

def lift : Strategy U R → Strategy U (X × R)
  | .stop b => .stop b
  | .ask r next => .ask r fun v ↦ lift (next v.2)

def player (u : X → Game.Player U R) : Game.Player U (X × R) :=
  fun v ↦ lift (u v.1 v.2)

theorem record (x : X) (a : Answer S R) (r : Request U) (t : Transcript U) :
    t.record r (attach x a) = t.record r a := by
  cases r <;> rfl

variable (G : X → Y → Game U Z S R) (graph : S → DAG)
    (same : ∀ x y, (G x y).graph = graph) (u : X → Game.Player U R)

section Run
include same

theorem execute_eq (x : X) (z : Z) (y : Y) (k : Nat) (w : Nat → Bool)
    (j : Nat) (s : S) (a : Strategy U R) :
    (game G graph).execute k (x,z,y) w j s (lift a) =
      (G x y).execute k z w j s a := by
  induction a generalizing j s with
  | stop b => simp only [lift, Game.execute, same, game]
  | ask r next ih =>
    let v := (G x y).call k z s r (if r.cost = 0 then none else some (w j))
    rw [lift, Game.execute, Game.execute]
    change ((game G graph).execute k (x,z,y) w (j+r.cost) v.state
      (lift (next v.reply))).record r (attach x v) = _
    rw [ih, record]

theorem run_eq (k : Nat) (w : Nat → Bool) (x : X) (z : Z) (y : Y) :
    (game G graph).run (player u) k w (x,z,y) = (G x y).run (u x) k w z :=
  execute_eq G graph same x z y k w 0 ((G x y).init k z).1 (u x ((G x y).init k z).2)

end Run

abbrev space (X Z Y : Type) : MeasurableSpace (X × Z × Y) :=
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSpace Y := ⊤
  inferInstance

noncomputable def law (X Z Y : Type) [Fintype X] [Fintype Z] [Fintype Y] :
    @Measure (X × Z × Y) (space X Z Y) :=
  @finite _ _ (space X Z Y)

variable [Fintype X] [Fintype Z] [Fintype Y]

theorem independent :
    letI : MeasurableSpace X := ⊤
    letI : MeasurableSpace Z := ⊤
    letI : MeasurableSpace Y := ⊤
    law X Z Y = (finite X).prod ((finite Z).prod (finite Y)) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSpace Y := ⊤
  change finite (X × Z × Y) = (finite X).prod ((finite Z).prod (finite Y))
  rw [finite_prod, finite_prod]

instance probability [Nonempty X] [Nonempty Z] [Nonempty Y] :
    IsProbabilityMeasure (law X Z Y) := by
  constructor
  simp [law, finite, Measure.uniformOfFinset_apply]
  exact ENNReal.div_self (by positivity) (by finiteness)

private theorem finite_mean {T : Type} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (p : T → Prop) :
    (finite T).real {a | p a} = 𝔼 a, if p a then (1 : ℝ) else 0 := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, measureReal_def, finite, Measure.uniformOfFinset_apply,
    Set.mem_ofPred_eq, Finset.card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast]

private theorem mean_pair {D E : Type} [Fintype D] [Fintype E] (p : D × E → ℝ) :
    (𝔼 a, p a) = 𝔼 d, 𝔼 e, p (d,e) := by
  simpa using Finset.expect_product Finset.univ Finset.univ p

theorem law_mean (p : X → Z → Y → Prop) :
    (law X Z Y).real {a | p a.1 a.2.1 a.2.2} =
      𝔼 x, 𝔼 z, 𝔼 y, if p x z y then (1 : ℝ) else 0 := by
  let _ := space X Z Y
  rw [law, finite_mean]
  simp only [mean_pair]

section Probability

attribute [local instance] space

include same

theorem outputProb (k : Nat) (b : Bool) (w : Nat → Bool) :
    (game G graph).outputProb (law X Z Y) (player u) k b w =
      𝔼 x, 𝔼 z, 𝔼 y, if Game.Accept k b ((G x y).run (u x) k w z) then (1 : ℝ) else 0 := by
  rw [Game.outputProb]
  refine (law_mean (fun x z y ↦ Game.Accept k b
    ((game G graph).run (player u) k w (x,z,y)))).trans ?_
  simp only [run_eq G graph same u]

theorem automatic_zero_of_safe (k : Nat) (b : Bool)
    (no : ∀ x z y, let t := (G x y).run (u x) k (fun _ ↦ b) z
      BeePred t.dag k t.log → t.autoWin = false) :
    (game G graph).automatic (law X Z Y) (player u) k b = 0 := by
  rw [Game.automatic]
  suffices empty : {a | let t := (game G graph).run (player u) k (fun _ ↦ b) a
      BeePred t.dag k t.log ∧ t.autoWin = true} = ∅ by
    rw [empty, measureReal_empty]
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨x,z,y⟩ h
  simp only [Set.mem_ofPred_eq, run_eq G graph same u] at h
  exact Bool.false_ne_true ((no x z y h.1).symm.trans h.2)

theorem automatic_zero (k : Nat) (b : Bool)
    (no : ∀ x z y, ((G x y).run (u x) k (fun _ ↦ b) z).autoWin = false) :
    (game G graph).automatic (law X Z Y) (player u) k b = 0 :=
  automatic_zero_of_safe G graph same u k b (fun x z y _ ↦ no x z y)

variable [Nonempty X] [Nonempty Z] [Nonempty Y]

theorem score_le_ki_of_safe (k : Nat)
    (no : ∀ b x z y, let t := (G x y).run (u x) k (fun _ ↦ b) z
      BeePred t.dag k t.log → t.autoWin = false) :
    (game G graph).advantage (law X Z Y) (player u) k ≤
      1/2 + (game G graph).ki (law X Z Y) (player u) k / 2 := by
  have bound := Game.score_le_ki (G := game G graph) (μ := law X Z Y)
    (A := player u) (κ := k) (Set.to_countable _).measurableSet
  rw [automatic_zero_of_safe G graph same u k true (no true),
    automatic_zero_of_safe G graph same u k false (no false), add_zero, zero_div, add_zero] at bound
  exact bound

theorem score_le_ki (k : Nat)
    (no : ∀ b x z y, ((G x y).run (u x) k (fun _ ↦ b) z).autoWin = false) :
    (game G graph).advantage (law X Z Y) (player u) k ≤
      1/2 + (game G graph).ki (law X Z Y) (player u) k / 2 :=
  score_le_ki_of_safe G graph same u k (fun b x z y _ ↦ no b x z y)

end Probability

end BeeKEMVariants.Dynamic.Play.Tape
