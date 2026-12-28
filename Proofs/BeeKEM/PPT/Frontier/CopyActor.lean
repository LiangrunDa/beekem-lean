module

public import Proofs.BeeKEM.PPT.Frontier.CopyBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

variable {M Q H N : Nat} {P : Suite} {τ : Type}
    (u : Bank P M Q) (C : Actor (User M) (Response (User M) P N) τ)

theorem only (d : Nat) : Redact.PublicOnly (actor u C) d := by
  intro j s _ _ x ask v l eq
  change (C.move s).value = _ at ask
  have same : reissue u x {v with held := l} = reissue u x v := by
    simp only [reissue,label,eq]
  simp only [actor,ask,reply,same]

theorem compile (d : Nat) (s : τ) :
    (actor u C).compile d s = adapt u (C.compile d s) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Actor.compile,Actor.compile]
    simp only [actor]
    cases h : (C.move s).value with
    | inl b => rfl
    | inr r =>
      simp only [adapt]
      congr 1
      funext y
      exact ih _

theorem realize (d : Nat) :
    (actor u C).player d = player u (C.player d) :=
  funext fun y ↦ compile u C d (C.boot y).value

theorem adapt_lim {s : Strategy (User M) (Response (User M) P N)} {d : Nat}
    (lim : s.Within d) : (adapt u s).Within d := by
  induction s generalizing d with
  | stop => simp [adapt,Strategy.Within]
  | ask r _ ih =>
    cases d with
    | zero => exact False.elim lim
    | succ d => exact fun y ↦ ih _ (lim (reply u r y))

theorem player_lim {A : Player P N M} {d : Nat} (lim : Game.QueryBound A d) :
    Game.QueryBound (player u A) d := fun y ↦ adapt_lim u (lim y)

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
