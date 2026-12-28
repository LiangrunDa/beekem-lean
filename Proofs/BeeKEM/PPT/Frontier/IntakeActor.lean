module

public import Proofs.BeeKEM.PPT.Frontier.IntakeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live Live.Wide Live.Wide.Select
open Select.Meter (Actor)
open Cost (Tick)

variable {P : Suite} {m n q : Nat} {I σ : Type} [DecidableEq I]
    (f : Selector P m q I) (d : I) (A : Actor.Tagged P m n q σ)

def gate : Actor.Tagged P m n q (Option σ) :=
  fun ids ↦ (A ids).map fun C ↦ {
    boot y := match y with
      | .inl (.ready pk) =>
        if f ids pk = d then (C.boot y).map some else ⟨none,1⟩
      | _ => ⟨none,1⟩
    move s := match s with
      | none => ⟨.inl false,1⟩
      | some v => C.move v
    resume s y := match s with
      | none => ⟨none,1⟩
      | some v => (C.resume v y).map some
  }

private theorem compile_some (ids : Wide.Slot q → P.PK) (k : Nat) (s : σ) :
    (gate f d A ids).value.compile k (some s) = (A ids).value.compile k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Actor.compile, Actor.compile]
    have step : (gate f d A ids).value.move (some s) = (A ids).value.move s := rfl
    rw [step]
    cases ((A ids).value.move s).value with
    | inl => rfl
    | inr req =>
      apply congrArg (Strategy.ask req)
      funext y
      exact ih _

theorem select_gate : Actor.select (gate f d A) = restrict f d (Actor.select A) := by
  funext ids y
  rcases y with (⟨pk⟩|_|_|_|_|_) | _
  · by_cases eq : f ids pk = d
    · have boot : ((gate f d A ids).value.boot (.inl (.ready pk))).value =
          some (((A ids).value.boot (.inl (.ready pk))).value) := by
        simp only [gate, Tick.map, eq, ite_true]
      simp only [Actor.select, Actor.player, restrict, eq, ite_true, boot, compile_some]
    · simp only [Actor.select, Actor.player, restrict, gate, Tick.map, eq, ite_false]
      rfl
  all_goals rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
