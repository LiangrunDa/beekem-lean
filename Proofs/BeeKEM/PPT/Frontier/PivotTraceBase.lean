module

public import Proofs.BeeKEM.PPT.Frontier.NestedFinal
public import Proofs.BeeKEM.Security.SelectLevelsRedactTouch

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open MeasureTheory IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select Levels
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    (e : Nat) (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits) (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z))

def pivotJournal (b : Bool) (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :=
  Agreement.journal ((Phase.Private.protocol S hh m q z).derived f).game k ω (fun _ ↦ b)
    (A (Derived.tags ω.1))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def gateRate (d₀ j : Nat) (b : Bool) : ℝ :=
  Phase.score (Phase.Private.protocol S hh m q z) f (fun x ↦
    Redact.player (S.fill z) (Veil.row _ k d₀ j)
      (EndFilter.wrap (EndClient.test m q (neg (scan m q d e)) z k) (A (Derived.tags x))))
    k (Wide.draws (S.S z) (m z) (q z) (h z)) b

noncomputable def seenMiss (d₀ i j : Nat) (b : Bool) : ℝ :=
  (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
    {ω | missed m q d e z k (Joint.run k (Phase.Private.protocol S hh m q z) f
          (fun ids ↦ Redact.player (S.fill z) (Veil.row _ k d₀ j) (A ids)) ω b) ∧
      Redact.Seen (S.fill z) d₀ i (pivotJournal hh S z k f A b ω)}

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces
