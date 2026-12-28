module

public import Proofs.BeeKEM.Security.SelectLevelsShareDirectory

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

theorem tail_choice (W : Law m) (d : Target.Selectors m q) (C : References m q) (a : Nat) :
    ∃ b, Accuracy a (mass q W (fun z k t ↦ low W d b z k t ∧ Spot.inBook d C z k t)) := by
  obtain ⟨l,u,le⟩ := C.poly
  refine ⟨l+a,max 1 u,fun z hz k _ ↦ ?_⟩
  obtain ⟨pos,start⟩ := max_le_iff.mp hz
  have bound := (low_cover W d C (l+a) z (clipped q z k)).trans
    (show (C.width z : ℝ≥0∞) ≤ z^l by exact_mod_cast le z start)
  rw [pow_add,mul_assoc] at bound
  have nz : (z : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt pos)
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero l nz)
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top z))).mp
  rw [mul_one]
  exact bound

def TailSmall (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∀ a, ∃ b, Accuracy a (mass q W (fun z k t ↦ p z k t ∧ low W d b z k t))

theorem tail_of_focus (ok : Focus W d p) : TailSmall W d p := by
  rw [focus_iff,detectable_iff] at ok
  intro a
  obtain ⟨C,few⟩ := ok (a+1)
  obtain ⟨b,tail⟩ := tail_choice W d C (a+1)
  refine ⟨b,(few.add tail).mono fun z k _ ↦ ?_⟩
  let j := clipped q z k
  change (W z j).value _ ≤ _
  rw [(W z j).split _ (Spot.inBook d C z j)]
  rw [add_comm]
  refine add_le_add ((W z j).mono ?_) ((W z j).mono fun t yes ↦ ⟨yes.1.2,yes.2⟩)
  exact fun t yes ↦ ⟨yes.1.1,yes.1.2.1,fun i h ↦ yes.2 ⟨i,h⟩⟩

theorem tail_eq : TailSmall W d p ↔
    History.FrequentValues q W (region d p) (tag W d) := by
  have eq (b : Nat) : History.omitted (region d p) (History.common W (tag W d) b) =
      fun z k t ↦ p z k t ∧ low W d b z k t :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ propext and_assoc
  simp only [TailSmall,History.FrequentValues,eq]

theorem focus_iff_tail : Focus W d p ↔ TailSmall W d p :=
  ⟨tail_of_focus,fun ok ↦ (resolves W d).focus (tail_eq.mp ok).typical⟩

theorem focus_iff_typical : Focus W d p ↔ History.Typical q W (region d p) (tag W d) :=
  focus_iff_tail.trans (tail_eq.trans History.typical_iff.symm)

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
