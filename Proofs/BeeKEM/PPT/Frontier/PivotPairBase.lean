module

public import Proofs.BeeKEM.PPT.Frontier.PivotTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open MeasureTheory IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select Levels
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning
open scoped symmDiff

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    (e : Nat) (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits) (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z))

def rowMiss (d₀ j : Nat) (b : Bool) : Set (Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :=
  {ω | missed m q d e z k (Joint.run k (Phase.Private.protocol S hh m q z) f
    (fun ids ↦ Redact.player (S.fill z) (Veil.row _ k d₀ j) (A ids)) ω b)}

def changed (d₀ j i : Nat) (b : Bool) :=
  rowMiss e d hh S z k f A d₀ j b \ rowMiss e d hh S z k f A d₀ i b

def cross (d₀ i : Nat) :=
  (changed e d hh S z k f A d₀ (i+1) i true ∆ changed e d hh S z k f A d₀ (i+1) i false) ∪
  (changed e d hh S z k f A d₀ i (i+1) true ∆ changed e d hh S z k f A d₀ i (i+1) false)

theorem changed_seen (d₀ i : Nat) (b : Bool)
    {ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))}
    (hit : ω ∈ changed e d hh S z k f A d₀ (i+1) i b ∪ changed e d hh S z k f A d₀ i (i+1) b) :
    Redact.Seen (S.fill z) d₀ i (pivotJournal hh S z k f A b ω) := by
  apply Redact.pivotal (S.fill z) (Phase.Private.protocol S hh m q z) f k ω (fun _ ↦ b) d₀ i
    (A (Derived.tags ω.1))
  intro same
  have eq : ω ∈ rowMiss e d hh S z k f A d₀ (i+1) b ↔ ω ∈ rowMiss e d hh S z k f A d₀ i b :=
    iff_of_eq (congrArg (missed m q d e z k) (congrArg Public.visible same))
  exact hit.elim (fun h ↦ h.2 (eq.mp h.1)) fun h ↦ h.2 (eq.mpr h.1)

theorem cross_seen (d₀ i : Nat)
    {ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))}
    (hit : ω ∈ cross e d hh S z k f A d₀ i) :
    ∃ b, Redact.Seen (S.fill z) d₀ i (pivotJournal hh S z k f A b ω) := by
  have seen := fun b ↦ changed_seen e d hh S z k f A d₀ i b (ω := ω)
  rcases hit with forward | backward
  · rcases Set.symmDiff_subset_union forward with yes | no
    · exact ⟨true,seen true (.inl yes)⟩
    · exact ⟨false,seen false (.inl no)⟩
  · rcases Set.symmDiff_subset_union backward with yes | no
    · exact ⟨true,seen true (.inr yes)⟩
    · exact ⟨false,seen false (.inr no)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem rowMiss_measurable (d₀ j : Nat) (b : Bool) :
    MeasurableSet (rowMiss e d hh S z k f A d₀ j b) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Endpoint.measurable (Phase.Private.protocol S hh m q z) f
    (fun x ↦ Redact.player (S.fill z) (Veil.row _ k d₀ j) (A (Derived.tags x)))
    k (fun _ ↦ missed m q d e z k) b

theorem changed_measurable (d₀ j i : Nat) (b : Bool) :
    MeasurableSet (changed e d hh S z k f A d₀ j i b) :=
  (rowMiss_measurable e d hh S z k f A d₀ j b).diff (rowMiss_measurable e d hh S z k f A d₀ i b)

theorem cross_measurable (d₀ i : Nat) : MeasurableSet (cross e d hh S z k f A d₀ i) := by
  have measurable := changed_measurable e d hh S z k f A d₀
  exact ((measurable (i+1) i true).symmDiff (measurable (i+1) i false)).union
    ((measurable i (i+1) true).symmDiff (measurable i (i+1) false))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces
