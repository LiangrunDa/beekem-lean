module

public import Proofs.BeeKEM.PPT.Frontier.BeforePlain
public import Proofs.BeeKEM.PPT.Frontier.BeforeStay

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Before

variable {U : Type} {P : Suite} {n : Nat}

variable [DecidableEq U] {I J : Public.Inputs U P}

theorem sync (hi : I.initial = J.initial) (hc : I.compromise = J.compromise)
    (o o' : Public.Root U P → Bits n) (p p' : ReadTree.Policy (Bits n))
    (k : Nat) (s : Public.State U P) (j : Nat)
    (a : Strategy U (Controller.Reply n (Live.Reply U P))) (old : empty s.1) :
    early (play o p I k s j a) = early (play o' p' J k s j a) := by
  induction a generalizing s j with
  | stop => rfl
  | ask r next ih =>
    rw [play,play]
    simp only [early, Transcript.record, List.takeWhile_cons,recorded]
    by_cases ok : plain s.1 r = true
    · rw [ite_eq_left ok, ite_eq_left ok, same hi hc k s r ok,same_response o o' p p' k s r j old]
      exact congrArg (List.cons _) (ih _ _ _ (stays J k s r old ok))
    · rw [ite_eq_right ok, ite_eq_right ok]

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
