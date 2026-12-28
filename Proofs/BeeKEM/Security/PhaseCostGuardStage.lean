module

public import Proofs.BeeKEM.Security.PhaseCostGuardShape
public import Proofs.BeeKEM.Security.PhaseIntegral

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n lo Q N : Nat}
    (p : Fin lo → Bits n) (k hi j : Nat)

theorem relay (r : Request U) (y : Answer U P n) :
    valid r (respond p j r y) = valid (send lo hi j r) y := by
  cases r with
  | challenge =>
    cases y with
    | inl a => simp only [send,respond]; split <;> rfl
    | inr x =>
      cases x with
      | none => simp only [send,respond]; split <;> rfl
      | some v => simp only [send,respond]; split <;> split <;> rfl
  | _ => rfl

variable [DecidableEq U]

theorem wrap (g : Seen U P) (qs : List (Query U)) (a : Play U P n) :
    Phase.wrap k hi p g qs j ((shape U P n).prune a) =
      (shape U P n).prune (Phase.wrap k hi p g qs j a) := by
  induction a generalizing j g qs with
  | stop b => rfl
  | ask r next ih =>
    rw [Rule.prune, Phase.wrap, Phase.wrap, Rule.prune]
    refine congrArg (Strategy.ask _) ?_
    funext y
    change Phase.wrap _ _ _ _ _ _
      (if valid r (respond p j r y) then _ else _) =
      if valid (send lo hi j r) y then _ else _
    rw [relay p hi j]
    split
    · exact ih _ _ _ _
    · rfl

theorem player (A : Player U P n) :
    Phase.player k hi p ((shape U P n).filter A) =
      (shape U P n).filter (Phase.player k hi p A) := by
  funext y
  simp only [Phase.player,Rule.filter]
  split
  · exact wrap _ _ _ _ _ _ _
  · rfl

variable (J : Partition Q N) (d : Seed n N Q) (A : Player U P n)

theorem stage :
    Phase.stage J k d ((shape U P n).filter A) =
      (shape U P n).filter (Phase.stage J k d A) := player _ _ _ _

theorem stage_run {S : Type} {M : Game U Ω S (Answer U P n)}
    (ok : (shape U P n).Sound M) (k' : Nat) (w : Nat → Bool) (ω : Ω) :
    M.run (Phase.stage J k d ((shape U P n).filter A)) k' w ω =
      M.run (Phase.stage J k d A) k' w ω := by rw [stage,ok.run]

theorem stage_final {S : Type} {M : Game U Ω S (Answer U P n)}
    (ok : (shape U P n).Sound M) (k' : Nat) (w : Nat → Bool) (ω : Ω) :
    M.finalState (Phase.stage J k d ((shape U P n).filter A)) k' w ω =
      M.finalState (Phase.stage J k d A) k' w ω := by rw [stage,ok.final]

variable (D : Data U Ω P n) (k' : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem raw_run :
    D.controller.source.game.run (Phase.stage J k d ((shape U P n).filter A)) k' w ω =
      D.controller.source.game.run (Phase.stage J k d A) k' w ω :=
  stage_run k J d A (original D) k' w ω

theorem raw_final :
    D.controller.final (Phase.stage J k d ((shape U P n).filter A)) k' w ω =
      D.controller.final (Phase.stage J k d A) k' w ω := by
  unfold Controller.final
  rw [stage_final k J d A (original D)]

theorem flex_run (f : Transform Ω n) :
    (D.derived f).game.run (Phase.stage J k d ((shape U P n).filter A)) k' w ω =
      (D.derived f).game.run (Phase.stage J k d A) k' w ω :=
  stage_run k J d A (derived D f) k' w ω

theorem flex_final (f : Transform Ω n) :
    D.derivedFinal f (Phase.stage J k d ((shape U P n).filter A)) k' w ω =
      D.derivedFinal f (Phase.stage J k d A) k' w ω := by
  unfold Data.derivedFinal
  rw [stage_final k J d A (derived D f)]

end Proofs.BeeKEM.Security.Live.Phase.Guard
