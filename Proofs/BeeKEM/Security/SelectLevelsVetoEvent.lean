module

public import Proofs.BeeKEM.Security.SelectLevelsVetoRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Y W : Type} {d j k u v : Nat}

variable {Ω : Type} [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (C : Ω → Actor U (Response U P n) σ) (p : Ω → Check U (Response U P n) σ)
    (q k : Nat) (b : Bool)

def part (keep : Bool) := D.derivedEvent f (fun x ↦ (machine (C x) (p x) keep).player q) k b

theorem event :
    D.derivedEvent f (fun x ↦ (C x).player q) k b =
      part D f C p q k b true ∪ part D f C p q k b false := by
  ext ω
  have split := run (q := q) (C ω.1) (p ω.1) (D.derived f).game k ω (fun _ ↦ b)
  simp only [part,Data.derivedEvent,Set.mem_ofPred_eq,Set.mem_union,Game.Accept]
  rcases split with ⟨yes,no⟩|⟨yes,no⟩ <;> simp [yes,no]

theorem disjoint :
    Disjoint (part D f C p q k b true) (part D f C p q k b false) := by
  apply Set.disjoint_left.mpr
  intro ω good bad
  rcases run (q := q) (C ω.1) (p ω.1) (D.derived f).game k ω (fun _ ↦ b) with
    ⟨_,no⟩|⟨_,no⟩
  · exact Bool.false_ne_true (no.symm.trans bad.2)
  · exact Bool.false_ne_true (no.symm.trans good.2)

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem mass (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ] :
    μ.real (D.derivedEvent f (fun x ↦ (C x).player q) k b) =
      μ.real (part D f C p q k b true) + μ.real (part D f C p q k b false) := by
  rw [event D f C p]
  exact measureReal_union (disjoint D f C p q k b) (D.derived_measurable f _ k b)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
