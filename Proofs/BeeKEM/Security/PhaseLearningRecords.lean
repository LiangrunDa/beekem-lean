module

public import Proofs.BeeKEM.Security.PhaseLearningLeast
public import Proofs.BeeKEM.Security.PhaseLearningFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}

variable {m q h N w p t : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

abbrev Records (bits m q N w : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Fin (w z) → Transcript (User (m z))

def fromTrace (P : Nat → Suite) (h : Nat → Nat) (F : Records bits m q N w) :
    Basic P bits m q h N w :=
  fun z k d i ↦ Rule.constant (P z) (h z) (least (q z) (F z k d i))

section Single

variable {P : Suite} {m q h k w : Nat}

def constant (P : Suite) (q h : Nat) (F : Fin w → Transcript (User m)) : Options P m q h w :=
  fun _ i ↦ Rule.constant P h (least q (F i))

theorem constant_covers (F : Fin w → Transcript (User m)) (x : Draw P m q h)
    (t : Transcript (User m)) (i : Fin w) :
    covers (constant P q h F) k x t i ↔ ValidMask (Common.all m) k t (least q (F i)) := Iff.rfl

def profile (q : Nat) (t : Transcript (User m)) : User m ⊕ Wide.Slot q → Bool :=
  Sum.elim (least q t).initial (least q t).row

theorem same_least {u v : Transcript (User m)} (eq : profile q u = profile q v) :
    least q u = least q v := by
  have first : (least q u).initial = (least q v).initial := funext fun x ↦ congrFun eq (.inl x)
  have rows : (least q u).row = (least q v).row := funext fun i ↦ congrFun eq (.inr i)
  exact congrArg₂ Mask.mk first rows

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : Nat} {b : ℝ}

def Representative (q : Nat) (μ : Measure Ω) (run : Ω → Transcript (User m))
    (F : Fin w → Transcript (User m)) : Prop :=
  ∀ label, μ.real {ω | profile q (run ω) = label} =
    rate (fun i ↦ decide (profile q (F i) = label))

def Spread (q k : Nat) (μ : Measure Ω) (run : Ω → Transcript (User m))
    (goal : Set Ω) (L : Nat) (b : ℝ) : Prop :=
  ∃ (bad : Set Ω) (types : Fin L → User m ⊕ Wide.Slot q → Bool),
    μ.real bad ≤ b ∧ ∀ ω ∈ goal, ω ∉ bad →
      Possible q k (run ω) ∧ ∃ j, profile q (run ω) = types j

theorem Spread.supports {run : Ω → Transcript (User m)} {goal : Set Ω}
    {F : Fin w → Transcript (User m)} (small : Spread q k μ run goal L b)
    (rep : Representative q μ run F) (X : Ω → Draw P m q h) :
    Supports μ goal (fun ω ↦ covers (constant P q h F) k (X ω) (run ω)) L 1 b := by
  obtain ⟨bad,types,base,all⟩ := small
  refine Supports.same_law (profile q ∘ run) (profile q ∘ F) types (fun j ↦ rep (types j))
    bad base (fun ω mem ok ↦ (all ω mem ok).2) ?_
  intro ω mem ok i same
  rw [constant_covers,same_least same,least_valid]
  exact (all ω mem ok).1

end Single

end Proofs.BeeKEM.Security.Live.Phase.Learning
