module

public import Proofs.BeeKEM.PPT.Frontier.CensusMargin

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

namespace Census

variable {U : Type} {P : Suite} {n r v : Nat}
open Lottery.Retry (mean)
open Classical Finset

namespace Board

variable [DecidableEq U] (B : Board U P n)
    (A : Voters U P n r) (D : Voters U P n v) (E : Transcript U → Prop)

def pivot (d : Nat) : Board U P n :=
  {B with policy := fun _ a j x ↦ if j < d then B.policy true a j x else B.policy false a j x}

theorem pivot_zero (s : Public.State U P) (j : Nat) (l : Line U) :
    (B.pivot 0).script false s j l = B.script false s j l := by
  induction l generalizing s j with
  | nil => rfl
  | cons x l ih =>
    have eq : (B.pivot 0).policy false = B.policy false := by
      funext a o z
      simp [pivot]
    rw [script,script]
    dsimp only
    rw [ih,eq]
    rfl

omit [DecidableEq U] in
private theorem same_response (out : Public.Root U P → Bits n)
    (p p' : ReadTree.Policy (Bits n)) (x : Request U) (j : Nat) (a : Public.Frame U P)
    (eq : ∀ i v, p i j v = p' i j v) :
    Before.response out p x j a = Before.response out p' x j a := by
  cases x <;> simp only [Before.response,eq]

theorem pivot_all (s : Public.State U P) (j : Nat) (l : Line U) {d : Nat}
    (le : j + l.length ≤ d) :
    (B.pivot d).script false s j l = B.script true s j l := by
  induction l generalizing s j with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons] at le
    have cost : x.cost ≤ 1 := by cases x <;> simp [Request.cost]
    have now : j < d := by omega
    rw [script,script]
    dsimp only
    rw [ih _ (j+x.cost) (by omega),
      same_response _ ((B.pivot d).policy false) (B.policy true) _ j _ (fun _ _ ↦ ite_eq_left now)]
    rfl

theorem freq_zero (l : Line U) :
    (B.pivot 0).freq A false l = B.freq A false l := by
  rw [freq,freq,votes,votes,pivot_zero]

theorem freq_all (l : Line U) {d : Nat} (le : l.length ≤ d) :
    (B.pivot d).freq A false l = B.freq A true l := by
  rw [freq,freq,votes,votes,pivot_all _ _ _ _ (by simpa using le)]

end Board

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
