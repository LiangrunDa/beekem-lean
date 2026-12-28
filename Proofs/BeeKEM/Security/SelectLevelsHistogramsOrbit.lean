module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsSymmetry

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense)
open LayerCuts (sampleSet)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {d r k B : Nat} {c : Seed m q h}

variable {α : Type} {F : α → Seed m q h}

variable [Fintype α] [Nonempty α]

def orbit (c : Seed m q d) : Group m q → Seed m q d := fun g ↦ act g c

theorem orbit_symmetric (c : Seed m q d) : symmetric (orbit c) :=
  fun g ↦ ⟨fun u ↦ u*g, fun _ _ eq ↦ mul_right_cancel eq,fun _ ↦ rfl⟩

omit [Nonempty α] in
theorem transfer {β : Type} [Fintype β] {G : β → Seed m q h} (hit : Dense F B k 0 i t)
    (f : α → β) (inj : Function.Injective f) (eq : ∀ u, G (f u) = F u)
    (card : Fintype.card β ≤ Fintype.card α) : Dense G B k 0 i t := by
  refine (card.trans hit).trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn f ?_ inj.injOn))
  intro u mem
  exact Density.mem_accepted.mpr (by rw [eq]; exact Density.mem_accepted.mp mem)

theorem some_orbit {A : α → Seed m q d} (sym : symmetric A) (H : Seed m q d → Seed m q h)
    (hit : Dense (H ∘ A) B k 0 i t) :
    ∃ u, Dense (H ∘ orbit (A u)) B k 0 i t := by
  let C (g : Group m q) := sampleSet (H ∘ act g ∘ A) k i t
  apply some_row (fun u ↦ sampleSet (H ∘ orbit (A u)) k i t) C
  · intro a b
    simp only [C,sampleSet,Density.mem_accepted,Function.comp_apply,orbit]
  intro g
  obtain ⟨f,inj,eq⟩ := sym g⁻¹
  change Dense (H ∘ act g ∘ A) B k 0 i t
  apply transfer hit f inj _ le_rfl
  intro u
  simp only [Function.comp_apply,eq,act_mul,inv_mul_cancel,act_one]

theorem some_shape {A : α → Seed m q d} (sym : symmetric A) (H : Seed m q d → Seed m q h)
    (hit : Dense (H ∘ A) B k 0 i t) :
    ∃ s, Dense (H ∘ orbit (representative s)) B k 0 i t := by
  obtain ⟨u,many⟩ := some_orbit sym H hit
  obtain ⟨g,eq⟩ := recover (A u)
  refine ⟨shape (A u),transfer many (fun a ↦ g*a) (fun _ _ e ↦ mul_left_cancel e) ?_ le_rfl⟩
  intro a
  simp only [Function.comp_apply,orbit,← act_mul,eq]

theorem orbit_iff :
    (∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (G : β → Seed m q h),
      symmetric G ∧ Dense G B k 0 i t) ↔
    ∃ c : Seed m q h, Dense (orbit c) B k 0 i t := by
  constructor
  · rintro ⟨β,fin,ne,G,sym,hit⟩
    obtain ⟨u,ok⟩ := some_orbit sym id hit
    exact ⟨G u,ok⟩
  rintro ⟨c,ok⟩
  exact ⟨_,inferInstance,inferInstance,orbit c,orbit_symmetric c,ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms
