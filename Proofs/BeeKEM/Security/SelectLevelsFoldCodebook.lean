module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalBound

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

structure Codebook (m q N : Nat → Nat) where
  poly : PolyBound N
  size : Nat → Nat
  width : PolyBound size
  code : ∀ z, Nat → Fin (size z) → Encoder (m z) (q z) (N z)
  fee : ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ w, (code z k w).Within (p z)

namespace Codebook

variable (G : Codebook m q N) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q)

noncomputable def rules (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q) (G : Codebook m q N) : Rules m q where
  size z := G.size z * FilterBook.count (N z) (L z)
  poly := G.width.mul (FilterBook.count_poly G.poly pl)
  entry z k x :=
    let w : Fin (G.size z) × Fin (FilterBook.count (N z) (L z)) := finProdFinEquiv.symm x
    (G.code z k w.1).policy (d z).2.2.1 (FilterBook.book (N z) (L z) w.2)
  read z k x :=
    let w : Fin (G.size z) × Fin (FilterBook.count (N z) (L z)) := finProdFinEquiv.symm x
    (G.code z k w.1).reader (d z).2.2.1 (FilterBook.book (N z) (L z) w.2)
  fee := by
    obtain ⟨p,pp,fast⟩ := G.fee
    refine ⟨_,Encoder.fee_poly pm pq G.poly pp,?_⟩
    intro z k pos _
    exact Encoder.steps _ _ _ (fast z k pos _)

def fits (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  Screen.Accept k i.val t →
    ∃ w, (G.code z k w).consistent hh k i t ∧ (G.code z k w).cost hh k i t ≤ L z

theorem covers_iff (z k : Nat) (t : Transcript (User (m z))) :
    (G.rules pm pq pl d).covers d z k t ↔
      ∃ w u, Covers (((G.code z k w).policy (d z).2.2.1 (FilterBook.book (N z) (L z) u)).atLog t)
        (Varying.positive q z) k (d z).2.2.1 t := by
  unfold Rules.covers
  simp only [rules]
  rw [← finProdFinEquiv.exists_congr_right,Prod.exists]
  simp only [Equiv.symm_apply_apply]

theorem adequate : (G.rules pm pq pl d).Adequate d (G.fits d L) := by
  intro z k _ _ t run hit yes
  obtain ⟨w,good,cheap⟩ := yes hit
  exact (G.covers_iff pm pq pl d z k t).mpr
    ⟨w,(G.code z k w).covered _ _ _ _ run hit good cheap⟩

def small (r a : Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t →
    ∃ w, (G.code z k w).Small (Varying.positive q z) k i t r (z^a+1)

theorem small_sub (r a : Nat) :
    RealSub q (G.small d r a) (G.fits d (Folded.Threshold.cost N r a)) := by
  intro z k _ _ t _ yes hit
  obtain ⟨w,ok⟩ := yes hit
  exact ⟨w,ok.1,(G.code z k w).cheap _ _ _ _ (Nat.succ_pos _) ok⟩

noncomputable def flex (S : Setup P bits) (T : FlexCase P bits m q) :=
  (G.rules pm pq pl T.d).flex (Spot.always m q) pm pq S T

noncomputable def raw (S : Setup P bits) (A : RawCase P bits m q) :=
  (G.rules pm pq pl A.d).raw (Spot.always m q) pm pq S A

noncomputable def root (S : Setup P bits) (A : RawCase P bits m q) :=
  (G.rules pm pq pl A.d).root (Spot.always m q) pm pq S A

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
