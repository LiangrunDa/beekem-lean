module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReach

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

def Thin (W : Law m) (d : Target.Selectors m q) (b z k : Nat)
    (r : Transcript (User (m z)) → Prop) :=
  ∀ c : Pool m q b z, (z : ℝ≥0∞)^b * (W z k).value (fun t ↦ r t ∧ serves d z k c.val t) ≤ 1

theorem thinning (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q) (b : Nat) :
    ∃ B : Rules m q, B.size = (fun z ↦ 2*z^b+1) ∧
      (∀ z k j, (B.read z k j).Within (budget q b z)) ∧
      ∀ z k, Thin W d b z k (B.gap d (Slice.clear d) z k) := by
  choose D ok using fun z k ↦ (W z k).exhaust (event d z k)
    (fun c : Pool m q b z ↦ serves d z k c.val) (z^b)
  have poly : PolyBound (fun z ↦ 2*z^b+1) :=
    ((PolyBound.const 2).mul (show PolyBound (fun z ↦ z^b) from ⟨b,0,fun _ _ ↦ le_rfl⟩)).add
      (PolyBound.const 1)
  let B : Rules m q := {
    size := fun z ↦ 2*z^b+1
    poly := poly
    entry := fun z k j ↦ (D z k j).val.policy
    read := fun z k j ↦ (D z k j).val.read
    fee := ⟨_,budget_poly pq b,fun z k _ j ↦ (D z k j).property⟩ }
  refine ⟨B,rfl,fun z k j ↦ (D z k j).property,fun z k c ↦ ?_⟩
  rw [← Nat.cast_pow]
  refine (mul_le_mul_right ((W z k).mono ?_) _).trans (ok z k c)
  exact fun t yes ↦ ⟨⟨yes.1.1,fun a hit ↦ yes.1.2 ⟨a,hit⟩⟩,yes.2⟩

noncomputable def choose (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q) (b : Nat) :=
  (thinning W d pq b).choose

def rest (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q)
    (R : Nat → Nat) : PublicEvent m := fun z ↦
  (choose W d pq (R z)).gap d (Slice.clear d) z

theorem thin_rest (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q)
    (R : Nat → Nat) (z k : Nat) :
    Thin W d (R z) z k (rest W d pq R z k) :=
  (thinning W d pq (R z)).choose_spec.2.2 z k

theorem Local.directories (ok : Local W d) (pq : PolyBound q) : Directories W d := by
  intro a
  obtain ⟨b,l,step⟩ := ok a
  obtain ⟨B,_,_,thin⟩ := thinning W d pq b
  refine ⟨B,l,fun z hz k pos ↦ ?_⟩
  let j := clipped q z k
  rw [← Nat.cast_pow]
  apply le_of_not_gt
  intro big
  obtain ⟨c,more⟩ := step z hz j (clipped_pos q z pos) (clipped_le q z k)
    (B.gap d (Slice.clear d) z j) (fun _ h ↦ h.1) big
  rw [Nat.cast_pow] at more
  exact more.not_ge (thin z j c)

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
