module

public import Proofs.BeeKEM.Security.SelectLevelsFilterRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

variable (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player (User m) P n) (k : Nat) (b : Bool) (i : Slot q) {L : Nat}

noncomputable def event (a : Fin (count q L)) :=
  D.derivedEvent f (fun x ↦ part k i a (B x)) k b

theorem member (a : Fin (count q L)) (ω : Coins Ω (Bits n)) :
    ω ∈ event D f B k b i a ↔
      Assigned k i a ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω) := by
  let t := (D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω
  change Game.Accept k true ((D.derived f).game.run (EndFilter.wrap (test i k a)
    (B ω.1)) k (fun _ ↦ b) ω) ↔ Assigned k i a t
  rw [EndFilter.actual,Game.Accept,tested]
  exact and_iff_right_of_imp fun h ↦ h.1.1.1.1

theorem outer_event {c : Target.Choice m q} (a : Fin (count q L)) (pos : 0 < k)
    (ok : ∀ x, Target.Before c (B x)) :
    D.derivedEvent f (fun x ↦ outer fill k c.2.2.1 a (B x)) 1 b =
      event D f B k b c.2.2.1 a := by
  ext ω
  exact (run fill k a D f ω (fun _ ↦ b) pos (ok ω.1)).trans (member D f B k b _ a ω).symm

theorem light_visible (t : Transcript (User m)) :
    Light L k i (Public.visible t) ↔ Light L k i t := by
  have eq : want (q := q) (Public.visible t) k = want t k := by funext j u; cases u <;> rfl
  have sy : need k i (Public.visible t) = need k i t := by simp only [need,eq]; rfl
  rw [Light,Light,price,price,sy]
  rfl

theorem split (L : Nat) :
    Endpoint.actual D f B k (fun _ ↦ Light L k i) b =
      ⋃ a : Fin (count q L), event D f B k b i a := by
  ext ω
  let t := (D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω
  change Light L k i (Public.visible t) ↔ _
  rw [light_visible,Set.mem_iUnion]
  constructor
  · intro yes
    obtain ⟨a,mem,_⟩ := (allocate (Timing.actual_derived D k ω (fun _ ↦ b) (B ω.1) f)).mp yes
    exact ⟨a,(member D f B k b i a ω).mpr mem⟩
  rintro ⟨a,hit⟩
  exact ((member D f B k b i a ω).mp hit).1

theorem disjoint {a c : Fin (count q L)} (ne : a ≠ c) :
    Disjoint (event D f B k b i a) (event D f B k b i c) := by
  refine Set.disjoint_left.mpr fun ω u v ↦ ?_
  exact ne (((member D f B k b i _ ω).mp u).2.unique ((member D f B k b i _ ω).mp v).2)

theorem mass [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ] (L : Nat) :
    μ.real (Endpoint.actual D f B k (fun _ ↦ Light L k i) b) =
      ∑ a : Fin (count q L), μ.real (event D f B k b i a) := by
  rw [split]
  exact measureReal_iUnion_fintype (fun _ _ ↦ disjoint D f B k b i)
    (fun _ ↦ D.derived_measurable f _ k b)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
