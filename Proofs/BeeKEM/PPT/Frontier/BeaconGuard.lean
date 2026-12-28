module

public import Proofs.BeeKEM.PPT.Frontier.BeaconTrack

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

namespace Beacon

variable {U : Type} {P : Suite} {n : Nat}

variable [DecidableEq U] {I : Public.Inputs U P}

theorem gate (check : Nat → Nat → P.PK → Bool) (o : Public.Root U P → Bits n)
    (p : ReadTree.Policy (Bits n)) (k : Nat) (s : Public.State U P) (j : Nat) (r : Request U)
    (ok : Before.plain s.1 r = true) :
    Levels.Gate.pass check r (Before.response o p r j (I.plain k s r)) = true := by
  cases r with
  | update u =>
    change Levels.Gate.pass check (.update u) (Sum.inl (I.process k s.1 (.update u)).reply :
      Archive.Response U P n) = true
    cases eq : s.1 with
    | none => rfl
    | some g =>
      have no : ((g.tree u).key u).isSome = false := by simpa [eq,Before.plain] using ok
      rw [Public.Inputs.process,ite_eq_right (by simp [no])]
      rfl
  | _ => rfl

theorem screen {known : P.PK → Bool} (listed : Screen.Lists I)
    (all : ∀ u, known (I.initial u) = true) (o : Public.Root U P → Bits n)
    (p : ReadTree.Policy (Bits n)) (k : Nat) (s : Public.State U P) (j : Nat) (r : Request U)
    (old : Before.empty s.1) (auth : Wave.Verified I s.1) :
    Screen.pass known r (Before.response o p r j (I.plain k s r)) = true := by
  cases r with
  | compromise u =>
    refine (Screen.snapshot_pass (n := n) (k := k) known listed s.1 u).mpr ?_
    intro x mem
    rw [held old auth mem, all]
  | _ => rfl

theorem guarded {known : P.PK → Bool} (check : Nat → Nat → P.PK → Bool)
    (listed : Screen.Lists I) (all : ∀ u, known (I.initial u) = true)
    (o : Public.Root U P → Bits n) (p : ReadTree.Policy (Bits n))
    (k : Nat) (s : Public.State U P) (j : Nat)
    (a : Strategy U (Controller.Reply n (Live.Reply U P))) (old : Before.empty s.1)
    (auth : Wave.Verified I s.1) :
    Before.early (Before.play o p I k s j (Levels.Gate.guard check (Screen.guard known a))) =
      Before.early (Before.play o p I k s j a) := by
  induction a generalizing s j with
  | stop => rfl
  | ask r next ih =>
    rw [Screen.guard,Levels.Gate.guard,Before.play,Before.play]
    simp only [Before.early,Transcript.record,List.takeWhile_cons,Before.recorded]
    by_cases ok : Before.plain s.1 r = true
    · rw [ite_eq_left ok, ite_eq_left ok, ite_eq_left (gate check o p k s j r ok),
        ite_eq_left (screen listed all o p k s j r old auth)]
      exact congrArg (List.cons _) (ih _ _ _ (Before.stays I k s r old ok) (auth.step k r))
    · rw [ite_eq_right ok, ite_eq_right ok]

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
