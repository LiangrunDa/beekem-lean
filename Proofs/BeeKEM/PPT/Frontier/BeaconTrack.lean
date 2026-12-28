module

public import Proofs.BeeKEM.PPT.Frontier.BeaconSame
public import Proofs.BeeKEM.PPT.Frontier.BeaconHeld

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

variable [DecidableEq U] {I J : Public.Inputs U P} {f g : U → P.SK}

theorem sync (hi : I.initial = J.initial) (fi : Answers I f) (gj : Answers J g)
    (o o' : Public.Root U P → Bits n) (p p' : ReadTree.Policy (Bits n))
    (k : Nat) (s : Public.State U P) (j : Nat)
    (a : Strategy U (Controller.Reply n (Live.Reply U P))) (old : Before.empty s.1)
    (auth : Wave.Verified I s.1)
    (keep : ∀ u, Visited (Before.play o p I k s j a) u → f u = g u) :
    Before.early (Before.play o p I k s j a) = Before.early (Before.play o' p' J k s j a) := by
  induction a generalizing s j with
  | stop => rfl
  | ask r next ih =>
    rw [Before.play,Before.play]
    simp only [Visited,Before.play,Before.early,Transcript.record,List.takeWhile_cons,Before.recorded] at keep ⊢
    by_cases ok : Before.plain s.1 r = true
    · rw [ite_eq_left ok, ite_eq_left ok]
      simp only [ite_eq_left ok,List.mem_cons] at keep
      have same : I.plain k s r = J.plain k s r := by
        apply same_step hi k s r ok
        rintro u rfl
        have h := keep u ⟨_,.inl rfl⟩
        have retained : I.retained s.1 k u = J.retained s.1 k u := by
          simp only [Public.Inputs.retained,hi]
        have src : ∀ v ∈ I.retained s.1 k u, v = I.initial u :=
          fun _ mem ↦ held old auth mem
        rw [← retained,fi u _ src,gj u _ (by rwa [← hi]),h]
      rw [← same,← Before.same_response o o' p p' k s r j old]
      exact congrArg (List.cons _) (ih _ _ _ (Before.stays I k s r old ok)
        (auth.step k r) (fun u ⟨v,mem⟩ ↦ keep u ⟨v,.inr mem⟩))
    · rw [ite_eq_right ok, ite_eq_right ok]

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
