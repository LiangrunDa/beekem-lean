module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceFull

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Agreement
open Phase.Private.Single
variable {U Y Ω : Type} [DecidableEq U] {k : Nat}

variable {F G : Test U}

omit [DecidableEq U] in
theorem judge_absorb (imp : ∀ t, (F t).value = true → (G t).value = true)
    (s : Observe.State U) (b : Bool) : judge G s (judge F s b) = judge F s b := by
  unfold judge
  cases b with
  | false => rfl
  | true =>
    cases eq : (F (snapshot s true)).value with
    | false => rfl
    | true => simp only [Bool.true_and,imp _ eq]

theorem gate_absorb (imp : ∀ t, (F t).value = true → (G t).value = true)
    (s : Observe.State U) (a : Strategy U Y) : gate G s (gate F s a) = gate F s a := by
  induction a generalizing s with
  | stop b => rw [gate,gate,judge_absorb imp]
  | ask r next ih =>
    simp only [gate]
    exact congrArg (Strategy.ask r) (funext fun y ↦ ih y _)

theorem absorb (imp : ∀ t, (F t).value = true → (G t).value = true)
    (A : Game.Player U Y) : wrap G (wrap F A) = wrap F A :=
  funext fun y ↦ gate_absorb imp _ (A y)

theorem idempotent (F : Test U) (A : Game.Player U Y) : wrap F (wrap F A) = wrap F A :=
  absorb (fun _ ↦ id) A

omit [DecidableEq U] in
theorem kept (F : Test U) (t : Transcript U) (yes : (accept F t).guess = true) :
    accept F t = t ∧ (F (Public.visible t)).value = true := by
  obtain ⟨_,pass⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨by simp [accept,pass],pass⟩

theorem run_filter (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (F : Test (User m)) (k : Nat) (b : Bool) (ω : Coins Ω (Bits n)) :
    Endpoint.run D f (fun x ↦ wrap F (B x)) k b ω = accept F (Endpoint.run D f B k b ω) := by
  unfold Endpoint.run
  rw [actual,visible_accept]

theorem selected (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (F : Test (User m)) (k : Nat)
    {p : Transcript (User m) → Prop} (pos : ∀ t, p t → t.guess = true) (b : Bool) :
    {ω | p (Endpoint.run D f (fun x ↦ wrap F (B x)) k b ω)} =
    {ω | p (Endpoint.run D f B k b ω) ∧ (F (Endpoint.run D f B k b ω)).value = true} := by
  ext ω
  simp only [Set.mem_ofPred_eq,run_filter]
  constructor
  · intro yes
    obtain ⟨same,pass⟩ := kept _ _ (pos _ yes)
    exact ⟨same ▸ yes,pass⟩
  rintro ⟨ok,pass⟩
  let v := Endpoint.run D f B k b ω
  have eq : accept F (Endpoint.run D f B k b ω) = Endpoint.run D f B k b ω := by
    change {v with guess := v.guess && (F v).value} = v
    have a : (F v).value = true := pass
    simp [a]
  rwa [eq]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter
