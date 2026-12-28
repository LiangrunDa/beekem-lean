module

public import Proofs.BeeKEM.Security.SelectLevelsCollectActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

variable (fill : P.SK) (c k : Nat) (C : Actor U (Response U P n) σ) (q : Nat)

theorem ask (j d : Nat) (l : Bag P) (s : σ) :
    let B := machine fill c k C q
    B.compile (d+1) ⟨j+1,none,l,s⟩ =
      match (C.move s).value with
      | .inl b => .stop b
      | .inr r => .ask r (fun y ↦ B.compile d (forward fill c k C s j l r y).value) := by
  dsimp only
  rw [Actor.compile]
  simp only [machine,move,resume]
  cases (C.move s).value <;> rfl

theorem compile (j d u : Nat) (l : Bag P) (s : σ) (room : 2*j ≤ d) :
    (machine fill c k C q).compile d ⟨j,none,l,s⟩ =
      Veil.cap (Narrow.top U k) u (gather fill c l (C.compile j s)) := by
  induction j generalizing d u l s with
  | zero =>
    cases d <;> rw [Actor.compile] <;> rfl
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [ask,Actor.compile]
      cases go : (C.move s).value with
      | inl b => rfl
      | inr r =>
        dsimp only [gather,Veil.cap,forward]
        congr 1
        funext y
        have eq (a : Nat) (x : Request U) (z : Response U P n) :
            Veil.trim (Narrow.top U k) a x z = Veil.trim (Narrow.top U k) 0 x z :=
          by
            cases x with
            | compromise => rcases z with z|z <;> [cases z <;> rfl;rfl]
            | _ => rfl
        rw [eq u]
        cases h : probe c r (Veil.trim (Narrow.top U k) 0 r y) with
        | none => exact ih _ _ _ _ (by omega)
        | some pair =>
          rcases pair with ⟨x,p⟩
          cases d with
          | zero => omega
          | succ d =>
            dsimp only [Option.map,Veil.cap]
            rw [waiting]
            congr 1
            funext z
            rw [eq (u+1)]
            exact ih _ _ _ _ (by omega)

theorem realizes (d : Nat) (room : 2*q ≤ d) :
    (machine fill c k C q).player d =
      Veil.limit (Narrow.top U k) (collect fill c (C.player q)) :=
  funext fun y ↦ compile fill c k C q q d 0 [] (C.boot y).value room

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
