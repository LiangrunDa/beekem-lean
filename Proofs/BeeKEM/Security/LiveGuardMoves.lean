module

public import Proofs.BeeKEM.Security.LiveOpenMatch
public import Proofs.BeeKEM.Security.LiveOpenCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}

namespace Public.Inputs

variable (I : Inputs U P) (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)
    (out : Root U P → Bits n)

def release (s : Option (Group U P)) : Request U → List (U × List P.PK)
  | .compromise x => [(x, I.retained s k x)]
  | _ => []

def releases (passed : Bool) (s : State U P) :
    Strategy U (Controller.Reply n (Reply U P)) → List (U × List P.PK)
  | .stop _ => []
  | .ask r next =>
    let a := I.plain k s r
    I.release k s.1 r ++
      match move i t dummy z out passed r a with
      | none => []
      | some b => releases b.1 a.state (next b.2)

def wallets (A : Game.Player U (Controller.Reply n (Reply U P))) : List (U × List P.PK) :=
  I.releases k i t dummy z out false (none, ∅) (A (.inl (.ready I.initial)))

end Public.Inputs

def Public.Given (give : U → P.PK → Bool) (ls : List (U × List P.PK)) : Prop :=
  ∀ x ps, (x, ps) ∈ ls → ∀ p ∈ ps, give x p = true

namespace Data

variable (D : Data U Ω P n) (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)
    (out : Public.Root U P → Bits n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

def SameMoves (j : Nat) (st : Controller.State U (State U Ω P) × Nat) (passed : Bool) :
    Strategy U (Controller.Reply n (Reply U P)) → Prop
  | .stop _ => True
  | .ask r next =>
    let a := D.controller.source.game.call k ω st r (if r.cost = 0 then none else some (w j))
    ∃ b, Public.move i t dummy z out passed r ((D.publicInputs ω.1).plain k (project st.1) r) =
        some (b, a.reply) ∧
      SameMoves (j + r.cost) a.state b (next a.reply)

def LinesUp (A : Game.Player U (Controller.Reply n (Reply U P))) : Prop :=
  let start := D.controller.source.game.init k ω
  D.SameMoves k i t dummy z out ω w 0 start.1 false (A start.2)

end Data
end Proofs.BeeKEM.Security.Live
