module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationThin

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
variable {a : Nat} {Z : Nat → Nat}

def Diagonal (W : Law m) (d : Target.Selectors m q) (a : Nat) (Z : Nat → Nat)
    (p : PublicEvent m) :=
  ∀ z, (∃ b, Z b = z ∧ Thin W d a b z (p z)) ∨
    ((∀ b, Z b ≠ z) ∧ p z = fun _ _ ↦ False)

theorem diagonal (ok : ∀ b, ∃ e, Thin W d a b (Z b) e) :
    ∃ p, Diagonal W d a Z p := by
  have each (z : Nat) : ∃ e,
      (∃ b, Z b = z ∧ Thin W d a b z e) ∨ ((∀ b, Z b ≠ z) ∧ e = fun _ _ ↦ False) := by
    by_cases active : ∃ b, Z b = z
    · obtain ⟨b,rfl⟩ := active
      obtain ⟨e,yes⟩ := ok b
      exact ⟨e,.inl ⟨b,rfl,yes⟩⟩
    exact ⟨fun _ _ ↦ False,.inr ⟨not_exists.mp active,rfl⟩⟩
  choose p hp using each
  exact ⟨p,hp⟩

theorem Diagonal.sub (diag : Diagonal W d a Z p) (z k t) :
    p z k t → eligible d z k t := by
  rcases diag z with ⟨_,_,thin⟩|⟨_,eq⟩
  · exact thin.1 k t
  simp [eq]

theorem Diagonal.large (diag : Diagonal W d a Z p) (grow : ∀ b, b+1 ≤ Z b) :
    ¬ UniformSmall (mass q W p) := by
  intro small
  obtain ⟨l,below⟩ := small.accuracy a
  rcases diag (Z l) with ⟨_,_,thin⟩|⟨absent,_⟩
  · obtain ⟨k,pos,le,large⟩ := thin.2.1
    have hi := below (Z l) (Nat.le_of_succ_le (grow l)) k pos
    rw [mass,show clipped q (Z l) k = k from min_eq_left le] at hi
    exact large.not_ge hi
  exact absent l rfl

theorem Diagonal.small (diag : Diagonal W d a Z p) (c : Single m q) :
    UniformSmall (mass q W (captured d p c)) := by
  apply UniformSmall.iff_accuracy.mpr
  intro n
  refine ⟨(Finset.range n).sup Z + 1,fun z hz k _ ↦ ?_⟩
  rcases diag z with ⟨b,eq,thin⟩|⟨_,empty⟩
  · let j := clipped q z k
    have le : n ≤ b := by
      by_contra! lt
      have := Finset.le_sup (f := Z) (Finset.mem_range.mpr lt)
      omega
    have pos : (1 : ℝ≥0∞) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    exact (mul_le_mul_left (pow_le_pow_right₀ pos le) _).trans (thin.2.2 j (c z j))
  have eq : captured d p c z (clipped q z k) = fun _ ↦ False := by
    funext t
    simp [captured,empty]
  rw [mass,eq,(W z _).empty,mul_zero]
  exact zero_le_one

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
