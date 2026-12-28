module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

variable {W : Law m} {p : Event m q}

def Diffuse (W : Law m) (p : Event m q) :=
  (∀ z k x, p z k x → eligible m q z k x) ∧
    ∀ c : Solo m q, UniformSmall (rate W (caught p c))

def Sparse (W : Law m) (p : Event m q) :=
  ∀ a, ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → Thin W q a z k (p z k)

theorem Thin.mono {a b z k : Nat} {s : Point (m z) (q z) → Prop}
    (ok : Thin W q b z k s) (one : 1 ≤ z) (le : a ≤ b) : Thin W q a z k s := by
  intro c
  have cost : Reach.budget q a z ≤ Reach.budget q b z := Nat.add_le_add_left (Nat.pow_le_pow_right one le) _
  let e : Pool m q b z := ⟨c.val,fun t u v ↦ (c.property t u v).trans cost⟩
  have power := pow_le_pow_right₀ (by exact_mod_cast one : (1 : ℝ≥0∞) ≤ z) le
  exact (mul_le_mul_left power _).trans (ok e)

theorem Sparse.small (ok : Sparse W p) (c : Solo m q) :
    UniformSmall (rate W (caught p c)) := by
  obtain ⟨u,⟨b,l,poly⟩,price⟩ := c.fee
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨r,low⟩ := ok (max a b)
  refine ⟨max 1 (max l r),fun z hz k pos ↦ ?_⟩
  let j := clipped q z k
  have one : 1 ≤ z := by omega
  have enough : u z ≤ Reach.budget q (max a b) z :=
    (poly z (by omega)).trans ((Nat.pow_le_pow_right one (le_max_right a b)).trans
      (Nat.le_add_left ..))
  let e : Pool m q (max a b) z := ⟨c.atWindow z j,fun t s v ↦
    (price z j (clipped_pos q z pos) t s v).trans enough⟩
  have cap := low z (by omega) j (clipped_pos q z pos) (clipped_le q z k) e
  have power := pow_le_pow_right₀ (by exact_mod_cast one : (1 : ℝ≥0∞) ≤ z) (le_max_left a b)
  exact (mul_le_mul_left power _).trans cap

theorem diffuse_rest (W : Law m) (pq : PolyBound q)
    {R : Nat → Nat} (rise : ∀ n, ∃ l, ∀ z ≥ l, n ≤ R z) :
    Diffuse W (rest W pq R) := by
  refine ⟨fun _ _ _ yes ↦ yes.1,Sparse.small ?_⟩
  intro a
  obtain ⟨l,high⟩ := rise a
  exact ⟨max l 1,fun z hz k _ _ ↦
    (rest_thin W pq R z k).mono (by omega) (high z (by omega))⟩

theorem Diffuse.sparse (ok : Diffuse W p) (pq : PolyBound q) : Sparse W p := by
  classical
  intro a
  have each (z k : Nat) : ∃ c : Pool m q a z,
      ((z:ℝ≥0∞)^a * (weighted W q z k).value (fun t ↦ p z k t ∧ pays z k c.val t) ≤ 1 →
        Thin W q a z k (p z k)) := by
    by_cases known : Thin W q a z k (p z k)
    · exact ⟨Reach.empty ..,fun _ ↦ known⟩
    obtain ⟨c,no⟩ := not_forall.mp known
    exact ⟨c,fun low ↦ (no low).elim⟩
  choose C bad using each
  let c : Solo m q :=
    ⟨fun z k ↦ (C z k).val,_,Reach.budget_poly pq a,fun z k _ ↦ (C z k).property⟩
  obtain ⟨l,low⟩ := (ok.2 c).accuracy a
  refine ⟨l,fun z hz k pos le ↦ bad z k ?_⟩
  have cap := low z hz k pos
  rw [rate,show clipped q z k = k from min_eq_left le] at cap
  exact cap

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
