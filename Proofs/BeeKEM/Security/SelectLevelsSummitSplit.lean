module

public import Proofs.BeeKEM.Security.SelectLevelsSummitTotal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (C : Ω → Actor U (Response U P n) σ) (p : Veto.Check U (Response U P n) σ)
    (b : Bool) (a : Slot q)

def branch (yes : Bool) :=
  event D f (fun x ↦ (Veto.machine (C x) p yes).player (q+1)) k b a

theorem split :
    event D f (fun x ↦ (C x).player (q+1)) k b a =
      branch D f k C p b a true ∪ branch D f k C p b a false := by
  ext ω
  simp only [branch,Set.mem_union,event_iff,Data.derivedEvent,Set.mem_ofPred_eq,Game.Accept]
  rcases Veto.run (q := q+1) (C ω.1) p ((D.derived f).game) k ω (fun _ ↦ b) with
    ⟨yes,no⟩|⟨yes,no⟩ <;> simp [yes,no]

theorem separate :
    Disjoint (branch D f k C p b a true) (branch D f k C p b a false) := by
  apply Set.disjoint_left.mpr
  intro ω hi hj
  have l := ((event_iff D f _ k b a ω).mp hi).1
  have r := ((event_iff D f _ k b a ω).mp hj).1
  rcases Veto.run (q := q+1) (C ω.1) p ((D.derived f).game) k ω (fun _ ↦ b) with
    ⟨_,no⟩|⟨_,no⟩
  · exact Bool.false_ne_true (no.symm.trans r.2)
  · exact Bool.false_ne_true (no.symm.trans l.2)

theorem rejected (ω : Coins Ω (Bits n)) :
    ω ∈ branch D f k C p b a false ↔
      ω ∈ event D f (fun x ↦ (C x).player (q+1)) k b a ∧
      Veto.declined (C ω.1) p (D.derived f).game k ω (fun _ ↦ b) (q+1) = true := by
  let G := (D.derived f).game
  let w := fun _ : Nat ↦ b
  have same : (G.run ((Veto.machine (C ω.1) p false).player (q+1)) k w ω).log =
      (G.run ((C ω.1).player (q+1)) k w ω).log := by
    have eq := congrArg Transcript.log (Veto.actual (C ω.1) p G k ω w 0 (q+1)
      ((C ω.1).boot (G.init k ω).2).value (G.init k ω).1)
    exact eq
  rw [branch,event_iff,event_iff]
  rw [same]
  exact (and_congr (Veto.accept (C ω.1) p G k ω w) Iff.rfl).trans and_right_comm

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ]

theorem branch_mass :
    μ.real (event D f (fun x ↦ (C x).player (q+1)) k b a) =
      μ.real (branch D f k C p b a true) + μ.real (branch D f k C p b a false) := by
  rw [split D f k C p b a]
  apply measureReal_union (separate D f k C p b a)
  unfold branch event
  apply D.derived_measurable

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
