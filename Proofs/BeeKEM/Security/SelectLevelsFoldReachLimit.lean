module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReachBest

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

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}

def Sparse (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∀ a, ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → Thin W d a z k (p z k)

theorem Thin.mono {a b z k : Nat} {s : Transcript (User (m z)) → Prop}
    (ok : Thin W d b z k s) (one : 1 ≤ z) (le : a ≤ b) : Thin W d a z k s := by
  intro c
  have cost : budget q a z ≤ budget q b z := Nat.add_le_add_left (Nat.pow_le_pow_right one le) _
  let e : Pool m q b z := ⟨c.val,fun t u v ↦ (c.property t u v).trans cost⟩
  have power := pow_le_pow_right₀ (by exact_mod_cast one : (1 : ℝ≥0∞) ≤ z) le
  exact (mul_le_mul_left power _).trans (ok e)

theorem Sparse.small (ok : Sparse W d p) (c : Solo m q) :
    UniformSmall (mass q W (accepts d p c)) := by
  obtain ⟨u,⟨b,l,poly⟩,price⟩ := c.fee
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨r,low⟩ := ok (max a b)
  refine ⟨max 1 (max l r),fun z hz k pos ↦ ?_⟩
  let j := clipped q z k
  have one : 1 ≤ z := by omega
  have enough : u z ≤ budget q (max a b) z :=
    (poly z (by omega)).trans ((Nat.pow_le_pow_right one (le_max_right a b)).trans
      (Nat.le_add_left ..))
  let e : Pool m q (max a b) z := ⟨c.atWindow z j,fun t s v ↦
    (price z j (clipped_pos q z pos) t s v).trans enough⟩
  have cap := low z (by omega) j (clipped_pos q z pos) (clipped_le q z k) e
  have power := pow_le_pow_right₀ (by exact_mod_cast one : (1 : ℝ≥0∞) ≤ z) (le_max_left a b)
  exact (mul_le_mul_left power _).trans cap

theorem diffuse_rest (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q)
    {R : Nat → Nat} (rise : ∀ n, ∃ l, ∀ z ≥ l, n ≤ R z) :
    Diffuse W d (rest W d pq R) := by
  refine ⟨fun _ _ _ yes ↦ yes.1,Sparse.small ?_⟩
  intro a
  obtain ⟨l,high⟩ := rise a
  exact ⟨max l 1,fun z hz k _ _ ↦
    (thin_rest W d pq R z k).mono (by omega) (high z (by omega))⟩

theorem Diffuse.sparse (ok : Diffuse W d p) (pq : PolyBound q) : Sparse W d p := by
  classical
  intro a
  have each (z k : Nat) : ∃ c : Pool m q a z,
      ((z:ℝ≥0∞)^a * (W z k).value (fun t ↦ p z k t ∧ serves d z k c.val t) ≤ 1 →
        Thin W d a z k (p z k)) := by
    by_cases known : Thin W d a z k (p z k)
    · exact ⟨empty ..,fun _ ↦ known⟩
    obtain ⟨c,no⟩ := not_forall.mp known
    exact ⟨c,fun low ↦ (no low).elim⟩
  choose C bad using each
  let c : Solo m q :=
    ⟨fun z k ↦ (C z k).val,_,budget_poly pq a,fun z k _ ↦ (C z k).property⟩
  obtain ⟨l,low⟩ := (ok.2 c).accuracy a
  refine ⟨l,fun z hz k pos le ↦ bad z k ?_⟩
  have cap := low z hz k pos
  rw [mass,show clipped q z k = k from min_eq_left le] at cap
  exact cap

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
