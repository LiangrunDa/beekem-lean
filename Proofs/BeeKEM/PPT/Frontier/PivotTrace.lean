module

public import Proofs.BeeKEM.PPT.Frontier.PivotTraceMeasure
import Proofs.BeeKEM.Security.VisibleRouteSquareEnds

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open MeasureTheory IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select Levels
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning

private theorem adapt_bound {U : Type} {P : Suite} {n l : Nat} (fill : P.SK) (p : Veil.Plan U)
    (j : Nat) {a : Strategy U (Agreement.Response U P n)} (lim : a.Within l) :
    (Redact.adapt fill p j a).Within l := by
  induction a generalizing j l with
  | stop => trivial
  | ask r next ih =>
    cases l with
    | zero => contradiction
    | succ => exact fun _ ↦ ih _ _ (lim _)

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    (e : Nat) (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits) (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z))
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem gateRate_missed (lim : ∀ ids, Game.QueryBound (A ids) (q z+1)) (d₀ j : Nat) (b : Bool) :
    gateRate e d hh S z k f A d₀ j b =
      (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | missed m q d e z k (Joint.run k (Phase.Private.protocol S hh m q z) f
          (fun ids ↦ Redact.player (S.fill z) (Veil.row _ k d₀ j) (A ids)) ω b)} := by
  let B : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    fun ids ↦ Redact.player (S.fill z) (Veil.row _ k d₀ j) (A ids)
  have limit : ∀ ids, Game.QueryBound (B ids) (q z+1) :=
    fun ids y ↦ adapt_bound _ _ 0 (lim ids y)
  unfold gateRate Phase.score
  simp only [VisibleRoute.Square.commute]
  rw [EndFilter.exact_event _ f (fun x ↦ B (Derived.tags x))]
  exact congrFun (event_rate e d hh S z k f B limit) b

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem pivot_rate (lim : ∀ ids, Game.QueryBound (A ids) (q z+1)) (d₀ i : Nat) (b : Bool) :
    gateRate e d hh S z k f A d₀ (i+1) b - gateRate e d hh S z k f A d₀ i b =
      seenMiss e d hh S z k f A d₀ i (i+1) b - seenMiss e d hh S z k f A d₀ i i b := by
  let D := Phase.Private.protocol S hh m q z
  let μ := law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))
  let B (j : Nat) : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    fun ids ↦ Redact.player (S.fill z) (Veil.row _ k d₀ j) (A ids)
  let E (j : Nat) := {ω | missed m q d e z k (Joint.run k D f (B j) ω b)}
  let T := {ω | Redact.Seen (S.fill z) d₀ i (pivotJournal hh S z k f A b ω)}
  have seen : MeasurableSet T := pivotJournal_measurable hh S z k f A b (Redact.Seen _ d₀ i)
  have off : E (i+1) \ T = E i \ T := by
    ext ω
    refine and_congr_left fun no ↦ ?_
    have same : (D.derived f).game.run (B (i+1) (Derived.tags ω.1)) k (fun _ ↦ b) ω =
        (D.derived f).game.run (B i (Derived.tags ω.1)) k (fun _ ↦ b) ω := by
      by_contra changed
      exact no (Redact.pivotal (S.fill z) D f k ω (fun _ ↦ b) d₀ i (A (Derived.tags ω.1)) changed)
    exact iff_of_eq (congrArg (missed m q d e z k) (congrArg Public.visible same))
  rw [gateRate_missed e d hh S z k f A lim, gateRate_missed e d hh S z k f A lim]
  change μ.real (E (i+1)) - μ.real (E i) = μ.real (E (i+1) ∩ T) - μ.real (E i ∩ T)
  rw [← measureReal_inter_add_sdiff (μ := μ) (s := E (i+1)) seen,
    ← measureReal_inter_add_sdiff (μ := μ) (s := E i) seen, off, add_sub_add_right_eq_sub]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces
