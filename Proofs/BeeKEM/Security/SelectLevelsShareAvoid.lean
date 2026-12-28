module

public import Proofs.BeeKEM.Security.SelectLevelsShareFocus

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

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}

def Avoids (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∀ b, UniformSmall (mass q W (fun z k t ↦ p z k t ∧ high W d b z k t))

theorem avoids_iff (sub : ∀ z k t, p z k t → Attention.eligible d z k t) :
    Diffuse W d p ↔ Avoids W d p := by
  refine ⟨fun diffuse b ↦ diffuse.inter_fixed (high_fixed W d b),fun avoid ↦ ⟨sub,?_⟩⟩
  intro c
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  let b := a+1
  have few : Accuracy b (mass q W (captured d (low W d b) c)) :=
    ⟨0,fun z _ k _ ↦ low_hit W d b z _ _⟩
  refine (((avoid b).accuracy b).add few).mono fun z k _ ↦ ?_
  let j := clipped q z k
  change (W z j).value _ ≤ _
  rw [(W z j).split _ (History.common W (tag W d) b z j)]
  exact add_le_add ((W z j).mono fun _ h ↦ ⟨h.1.1,sub _ _ _ h.1.1,h.2⟩)
    ((W z j).mono fun _ h ↦ ⟨⟨sub _ _ _ h.1.1,h.2⟩,h.1.2⟩)

noncomputable def tail (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) :
    PublicEvent m := fun z k ↦ low W d (R z) z k

theorem diffuse_tail (W : Law m) (d : Target.Selectors m q) (rise : Growing R) :
    Diffuse W d (tail W d R) := by
  refine ⟨fun _ _ _ yes ↦ yes.1,fun c ↦ UniformSmall.iff_accuracy.mpr fun a ↦ ?_⟩
  obtain ⟨u,le⟩ := rise.2.2 a
  refine ⟨max 1 u,fun z hz k _ ↦ ?_⟩
  obtain ⟨pos,start⟩ := max_le_iff.mp hz
  have h := pow_le_pow_right₀ (by exact_mod_cast pos : (1 : ℝ≥0∞) ≤ z) (le z start)
  exact (mul_le_mul_left h _).trans (low_hit W d (R z) z _ _)

theorem detectable_iff : Detectable W d ↔
    History.FrequentValues q W (Attention.eligible d) (tag W d) := by
  constructor
  · intro all
    have ok := tail_eq.mp (tail_of_focus (all.focus (fun _ _ _ ↦ True)))
    intro a
    obtain ⟨b,few⟩ := ok a
    exact ⟨b,few.mono (mass_mono fun _ _ _ _ _ h ↦ ⟨⟨trivial,h.1⟩,h.2⟩)⟩
  exact fun yes ↦ (resolves W d).detectable yes.typical

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
