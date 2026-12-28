module

public import Proofs.BeeKEM.Security.SelectLevelsFoldErrors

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

structure Features (m q N : Nat → Nat) where
  poly : PolyBound N
  code : ∀ z, Nat → Encoder (m z) (q z) (N z)
  fee : ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (code z k).Within (p z)

namespace Features

variable (F : Features m q N) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q)

noncomputable def rules (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q) (F : Features m q N) : Rules m q where
  size z := FilterBook.count (N z) (L z)
  poly := FilterBook.count_poly F.poly pl
  entry z k a := (F.code z k).policy (d z).2.2.1 (FilterBook.book (N z) (L z) a)
  read z k a := (F.code z k).reader (d z).2.2.1 (FilterBook.book (N z) (L z) a)
  fee := by
    obtain ⟨p,pp,fast⟩ := F.fee
    refine ⟨_,Encoder.fee_poly pm pq F.poly pp,?_⟩
    exact fun z k pos _ ↦ Encoder.steps _ _ _ (fast z k pos)

def fits (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t →
    (F.code z k).consistent (Varying.positive q z) k (d z).2.2.1 t ∧
    (F.code z k).cost (Varying.positive q z) k (d z).2.2.1 t ≤ L z

theorem adequate : (F.rules pm pq pl d).Adequate d (F.fits d L) := by
  intro z k _ _ t run hit yes
  exact (F.code z k).covered _ _ _ _ run hit (yes hit).1 (yes hit).2

def small (r a : Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t →
    (F.code z k).Small (Varying.positive q z) k (d z).2.2.1 t r (z^a+1)

theorem small_sub (r a : Nat) :
    RealSub q (F.small d r a) (F.fits d (Folded.Threshold.cost N r a)) := by
  intro z k _ _ t _ yes hit
  exact ⟨(yes hit).1,(F.code z k).cheap _ _ _ _ (Nat.succ_pos _) (yes hit)⟩

noncomputable def flex (S : Setup P bits) (T : FlexCase P bits m q) :=
  (F.rules pm pq pl T.d).flex (Spot.always m q) pm pq S T

noncomputable def raw (S : Setup P bits) (A : RawCase P bits m q) :=
  (F.rules pm pq pl A.d).raw (Spot.always m q) pm pq S A

noncomputable def root (S : Setup P bits) (A : RawCase P bits m q) :=
  (F.rules pm pq pl A.d).root (Spot.always m q) pm pq S A

end Features

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
