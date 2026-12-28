module

public import Proofs.BeeKEM.PPT.Frontier.PorchWalk

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Live Live.Wide Live.Wide.Select IdealSecret

def early {U : Type} : Query U → Bool
  | .compromise .. => true
  | _ => false

private theorem walk_execute {P : Suite} {m n : Nat} {Ω σ : Type}
    (G : Game (User m) Ω σ (Phase.Answer (User m) P n)) (k : Nat) (ω : Ω) (s : σ)
    (pk : User m → P.PK) (sk : User m → P.SK)
    (step : ∀ u, G.call k ω s (.compromise u) none = ⟨s,blank pk sk u,0,∅,false⟩)
    (a : Strategy (User m) (Phase.Answer (User m) P n)) (j : User m) :
    walk pk sk a j = false ↔
      Query.compromise j ∅ ∈ (G.execute k ω (fun _ ↦ false) 0 s a).log.takeWhile early := by
  induction a with
  | stop => simp [walk, Game.execute]
  | ask r f ih =>
    cases r with
    | compromise u =>
      simp [walk,Game.execute,Request.cost,step,Transcript.record,Request.record,
        List.takeWhile_cons,early,ih]
      exact or_iff_not_imp_left.symm
    | _ =>
      simp [walk,Game.execute,Transcript.record,Request.record,early]

theorem walk_prefix {P : Suite} {m q n h k : Nat} (hh : 0 < h) (K : Keys P)
    (e : P.SK ↪ Bits n) (F : Transform (Draw P m q h) n) (pos : 1 ≤ k)
    (A : Derived.Tagged P n m q) (x : Draw P m q h) (y : Nat → Bits n) (j : User m) :
    let pk := Intake.initial x
    let a := A (Derived.tags x) (.inl (.ready pk))
    let t := Levels.Groups.transcript hh K e F k A x y
    walk pk (fun i ↦ K.sk (pk i)) a j = false ↔ Query.compromise j ∅ ∈ t.log.takeWhile early := by
  intro pk a t
  let G := ((generate m q h hh K e).derived F).game
  let s := (G.init k (x,y)).1
  let sk := fun i ↦ K.sk (pk i)
  refine walk_execute G k (x,y) s pk sk ?_ a j
  intro u
  change Answer.mk s (.inl (.snapshot ⟨∅,0,none,[],[(pk u,sk u)].take k⟩) : Phase.Answer (User m) P n) 0 ∅ false = _
  rw [List.take_of_length_le (by simpa using pos : [(pk u,sk u)].length ≤ k)]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
