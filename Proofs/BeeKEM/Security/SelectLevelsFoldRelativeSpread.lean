module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelativeGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

namespace Relative

open Pinned (Schedule Precise selectFlex selectRaw FlexOnly RawOnly)

variable (a b : Nat) (W : Law m) (d : Target.Selectors m q)
    (pm : PolyBound m) (pq : PolyBound q) (s : Pinned.Schedule q) (V : Law m)

def Spread : Prop :=
  ∀ z, let k := s.win z
       let M := (V z k).value (event d z k)
       (M = 0 ∨ 1 < (z:ℝ≥0∞)^a * M) ∧
       ∀ c : Pool m q b z, (z:ℝ≥0∞)^(b+b) *
         (V z k).value (fun t ↦ event d z k t ∧ serves d z k c.val t) ≤ M

variable (part : ∀ z (p : Transcript (User (m z)) → Prop), (∀ t, p t → t.guess = true) →
    (V z (s.win z)).value p = (W z (s.win z)).value
      (fun t ↦ p t ∧ ((screen a b W d pm pq).run z (s.win z) t).value = true))
include part

theorem restricted (z : Nat) (p : Transcript (User (m z)) → Prop)
    (sub : ∀ t, p t → event d z (s.win z) t) :
    (V z (s.win z)).value p = (W z (s.win z)).value
      (fun t ↦ p t ∧ trim a W (tail a b W d pq) z (s.win z) t) := by
  rw [part z p (fun t yes ↦ (sub t yes).2.2.2.2.1.2)]
  apply congrArg
  funext t
  apply propext
  apply and_congr_right
  intro h
  obtain ⟨pos,le,real,_,hit⟩ := sub t h
  exact (and_iff_right hit.1).symm.trans (screen_iff a b W d pm pq z _ pos le t real)

theorem mass_eq (z : Nat) :
    (V z (s.win z)).value (event d z (s.win z)) =
      (W z (s.win z)).value (trim a W (tail a b W d pq) z (s.win z)) := by
  rw [restricted a b W d pm pq s V part z _ (fun _ ↦ id)]
  apply congrArg
  funext t
  exact propext (and_iff_right_of_imp (fun h ↦ h.1.1))

theorem spread : Spread a b d s V := by
  intro z
  let k := s.win z
  let p := tail a b W d pq
  have mass := mass_eq a b W d pm pq s V part z
  by_cases keep : heavy a W p z k
  · have eq : trim a W p z k = p z k := by funext t; simp only [trim,keep,and_true]
    rw [eq] at mass
    refine ⟨.inr (mass.symm ▸ keep),fun c ↦ ?_⟩
    by_cases one : 1 ≤ z
    · have price : budget q b z ≤ budget q (power a b) z :=
        Nat.add_le_add_left (Nat.pow_le_pow_right one (by unfold power; omega)) _
      let e : Pool m q (power a b) z := ⟨c.val,fun t l v ↦ (c.property t l v).trans price⟩
      have cap := (thinning W d pq (power a b)).choose_spec.2.2 z k e
      rw [restricted a b W d pm pq s V part z _ (fun _ h ↦ h.1),eq,mass]
      apply (ENNReal.mul_le_mul_iff_right
        (show (z:ℝ≥0∞)^a ≠ 0 by positivity) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top z))).mp
      rw [← mul_assoc,← pow_add]
      exact (mul_le_mul_right ((W z k).mono fun _ h ↦ ⟨h.2,h.1.2⟩) _).trans (cap.trans keep.le)
    have sm : (z:ℝ≥0∞) ≤ 1 := by exact_mod_cast (by omega : z ≤ 1)
    exact (mul_le_mul_left (pow_le_one₀ bot_le sm) _).trans
      (by rw [one_mul]; exact (V z k).mono fun _ h ↦ h.1)
  have eq : trim a W p z k = fun _ ↦ False := by funext t; simp only [trim,keep,and_false]
  rw [eq,(W z k).empty] at mass
  refine ⟨.inl mass,fun c ↦ ?_⟩
  have zero := ((V z k).mono (p := fun t ↦ event d z k t ∧ serves d z k c.val t)
    (fun _ h ↦ h.1)).trans_eq mass
  rw [le_antisymm zero bot_le,mul_zero]
  exact bot_le

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
