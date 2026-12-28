module

public import Proofs.BeeKEM.Security.CommonPackSlice
public import Proofs.BeeKEM.Security.CommonPackBoundary
public import Proofs.BeeKEM.Security.PhaseJournal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

structure Device (P : Suite) (n m : Nat) where
  src : Public.Inputs (User m) P
  out : Public.Root (User m) P → Bits n
  test : Nat → P.PK → Bool
  listed : P.PK → Bool

namespace Device

variable (D : Device P n m) (π : ReadTree.Policy (Bits n)) (k : Nat)

def response (c : Nat) (r : Request (User m)) (a : Public.Frame (User m) P) :
    Phase.Answer (User m) P n :=
  a.reply.map id (Option.map fun p ↦
    match r with
    | .challenge .. => π (p.op-1) c (D.out p)
    | _ => D.out p)

theorem reading {T : Type} (c : Nat) (r : Request (User m)) (a : Public.Frame (User m) P)
    (go : Phase.Answer (User m) P n → Public.Program (User m) P n T) :
    ((Public.reading r c a go).fill D.out).eval π =
      ((go (D.response π c r a)).fill D.out).eval π := by
  cases eq : a.reply with
  | inl => simp [Public.reading,response,eq]
  | inr y =>
    cases y with
    | none => simp [Public.reading,response,eq]
    | some p =>
      cases r <;> simp [Public.reading,response,eq,Public.Program.fill,ReadTree.eval]

def pass (r : Request (User m)) (y : Phase.Answer (User m) P n) : Bool :=
  Gate.pass D.test r y && Screen.pass D.listed r y

def monitor (a : Phase.Play (User m) P n) : Phase.Play (User m) P n :=
  Gate.guard D.test (Screen.guard D.listed a)

def trace (c : Nat) (st : Public.State (User m) P) :
    Phase.Play (User m) P n → Transcript (User m)
  | .stop b => ⟨Public.graph st,[],b,false⟩
  | .ask r next =>
    let a := D.src.plain k st r
    let y := D.response π c r a
    let tail := if D.pass r y then trace (c+r.cost) a.state (next y)
                else ⟨Public.graph a.state,[],false,false⟩
    tail.record r a

theorem script (c : Nat) (st : Public.State (User m) P)
    (save : Transcript (User m) → Transcript (User m)) (a : Phase.Play (User m) P n) :
    ((D.src.script k st c save (D.monitor a)).fill D.out).eval π =
      save (D.trace π k c st a) := by
  induction a generalizing st c save with
  | stop => rfl
  | ask r next ih =>
    rw [monitor,Screen.guard,Gate.guard,Public.Inputs.script,trace]
    dsimp only
    rw [D.reading]
    let f := D.src.plain k st r
    let y := D.response π c r f
    cases g : Gate.pass D.test r y <;> cases w : Screen.pass D.listed r y <;>
      simp only [pass,show Gate.pass D.test r (D.response π c r (D.src.plain k st r)) = _ from g,
        show Screen.pass D.listed r (D.response π c r (D.src.plain k st r)) = _ from w,
        Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte]
    all_goals first | rfl | exact ih _ _ _ _

end Device

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
