module

public import Proofs.BeeKEM.Security.SelectLevelsFocusBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}
variable {R U : Nat → Nat} {a b : Nat}

def restrict {X : Type} (μ : Weights X) (p : X → Prop) : Weights X where
  value r := μ.value (fun x ↦ p x ∧ r x)
  empty := by simp [μ.empty]
  bound _ := μ.bound _
  mono sub := μ.mono fun _ yes ↦ ⟨yes.1,sub _ yes.2⟩
  split r s := by
    simpa only [and_assoc] using μ.split (fun x ↦ p x ∧ r x) s

def withinEvent (W : Law m) (p : PublicEvent m) : Law m :=
  fun z k ↦ restrict (W z k) (p z k)

def Focus (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) : Prop :=
  ∀ r, Diffuse W d r →
    UniformSmall (mass q W (fun z k t ↦ p z k t ∧ r z k t))

theorem focus_iff : Focus W d p ↔ Detectable (withinEvent W p) d := by
  constructor
  · intro ok r sub none
    let v : PublicEvent m := fun z k t ↦ p z k t ∧ r z k t
    have diffuse : Diffuse W d v := by
      refine ⟨fun z k t yes ↦ sub z k t yes.2,fun c ↦ (none c).mono fun z k _ ↦ ?_⟩
      exact (W z _).mono fun _ yes ↦ ⟨yes.1.1,yes.1.2,yes.2⟩
    refine (ok v diffuse).mono fun z k _ ↦ ?_
    exact (W z _).mono fun _ yes ↦ ⟨yes.1,yes⟩
  intro ok r diffuse
  refine ok r diffuse.1 fun c ↦ (diffuse.2 c).mono fun z k _ ↦ ?_
  exact (W z _).mono fun _ yes ↦ yes.2

theorem Focus.mono (ok : Focus W d p) (sub : ∀ z k t, r z k t → p z k t) :
    Focus W d r :=
  fun _ diffuse ↦ (ok _ diffuse).mono (mass_mono
    fun z k _ _ t yes ↦ ⟨sub z k t yes.1,yes.2⟩)

theorem Detectable.focus (all : Detectable W d) (p : PublicEvent m) : Focus W d p :=
  fun r diffuse ↦ (all r diffuse.1 diffuse.2).mono (mass_mono fun _ _ _ _ _ h ↦ h.2)

theorem focus_of_common (pm : PolyBound m) (pq : PolyBound q) (ok : Admission.Common d p) :
    Focus W d p :=
  fun _ diffuse ↦ (diffuse.restrict pm pq ok).mono (mass_mono
    fun _ _ _ _ _ yes ↦ ⟨yes.2,yes.1⟩)

theorem focus_precise (pm : PolyBound m) (pq : PolyBound q) : Focus W d p ↔
    ∀ a, ∃ r, Admission.Common d r ∧
      Accuracy a (mass q W (fun z k t ↦ p z k t ∧ ¬ r z k t)) :=
  focus_iff.trans (detectable_precise pm pq)

theorem focus_remaining : Focus W d p ↔
    ∀ R, Growing R → UniformSmall (mass q W
      (fun z k t ↦ p z k t ∧ remaining W d R z k t)) := by
  constructor
  · exact fun ok _ rise ↦ ok _ (diffuse_remaining W d rise)
  intro all r diffuse
  obtain ⟨U,rise,inside⟩ := diffuse.inside_slow
  refine ((all U rise).add (inside U fun _ ↦ le_rfl)).mono fun z k _ ↦ ?_
  let j := clipped q z k
  rw [mass,(W z j).split _ (remaining W d U z j)]
  exact add_le_add ((W z j).mono fun _ h ↦ ⟨h.1.1,h.2⟩) ((W z j).mono fun _ h ↦ ⟨h.1.2,h.2⟩)

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
