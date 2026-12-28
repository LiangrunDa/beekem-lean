module

public import Proofs.BeeKEM.Security.PhaseCostGuardRun
public import Proofs.BeeKEM.Security.PhasePlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n : Nat}

def ordinary : Request U → Reply U P → Bool
  | .compromise _, .snapshot _ => true
  | .compromise _, _ => false
  | _, .denied => true
  | .create _ [], .created .. => true
  | .add .., .published .. | .remove .., .published .. | .update .., .published .. => true
  | .deliver .., .delivered _ => true
  | _, _ => false

def valid : Request U → Answer U P n → Bool
  | .challenge .., .inr _ | .reveal .., .inr _ => true
  | .challenge .., _ | .reveal .., _ => false
  | r, .inl y => ordinary r y
  | _, _ => false

def initial : Answer U P n → Bool
  | .inl (.ready _) => true
  | _ => false

def shape (U : Type) (P : Suite) (n : Nat) : Rule U (Answer U P n) where
  ready y := ⟨initial y,3⟩
  accepts r y := ⟨valid r y,8⟩

theorem shape_price (U : Type) (P : Suite) (n : Nat) : (shape U P n).Price 8 :=
  ⟨fun _ ↦ (by decide : 3 ≤ 8),fun _ _ ↦ le_rfl⟩

variable [DecidableEq U] (D : Data U Ω P n)

theorem transition (k : Nat) (s : State U Ω P) (r : Request U) :
    ordinary r (D.transition k s r).answer.reply = true := by
  rcases s with ⟨ω,_ | g⟩ <;> cases r
  all_goals first
    | rfl
    | (rename_i _ others; cases others <;> rfl)
    | (simp only [Data.transition,Data.issue]; split <;> rfl)
    | (simp only [Data.transition,Data.deliver]; split <;> first | rfl | split <;> rfl)

theorem original : (shape U P n).Sound D.controller.source.game where
  ready _ _ := rfl
  accepts k ω s r b := by
    cases r with
    | challenge => cases b <;> rfl
    | reveal | compromise => rfl
    | _ => exact transition D k s.1.1 _

theorem derived (f : Transform Ω n) : (shape U P n).Sound (D.derived f).game where
  ready _ _ := rfl
  accepts k ω s r b := by
    cases r with
    | challenge => cases b <;> rfl
    | reveal | compromise => rfl
    | _ => exact transition D k s.1.1 _

end Proofs.BeeKEM.Security.Live.Phase.Guard
