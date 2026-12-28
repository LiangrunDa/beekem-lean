module

public import Proofs.BeeKEM.Security.SelectLevelsRankedFit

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

open Replay.Nearby (Deck)
open Replay.Ranked (Code)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

structure RankGuide (m q : Nat → Nat) where
  width : Nat → Nat
  poly : PolyBound width
  table : ∀ z, Nat → Fin (width z) → Code (m z) (q z) (height q z)
  radius : Nat → Nat
  mask : Budgeted q radius
  threshold : Threshold radius
  limit : Nat → Nat
  positive : ∀ z, 0 < limit z
  budget : PolyBound limit

namespace RankGuide

variable (C : RankGuide m q) (d : Target.Selectors m q)

def pending (z k : Nat) : Transcript (User (m z)) → Prop :=
  Replay.Ranked.pending (C.table z k) k (C.threshold.val z k) (C.limit z) (d z).2.2.1

theorem six : PolyBound (fun z ↦ 6^C.radius z) := by
  obtain ⟨c,l,le⟩ := pow_poly (Cover.log_iff.mp C.mask.logarithmic) 3
  refine ⟨c,l,fun z hz ↦ le_trans ?_ (le z hz)⟩
  dsimp only
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

def count (z : Nat) :=
  C.width z * (C.mask.size m z * (C.mask.size m z * Replay.Ranked.width (C.radius z) (C.limit z)))

theorem count_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound C.count :=
  let sz := C.mask.size_poly pm pq
  C.poly.mul (sz.mul (sz.mul (C.six.mul (pow_poly C.budget 2))))

noncomputable def book (z k : Nat) : Deck (m z) (q z) (height q z) (C.count z) :=
  Replay.Ranked.deck (C.table z k) (C.mask.array m z) (C.positive z) (d z).2.2.1 (C.radius z)

theorem rich_at (z k : Nat) :
    Replay.Ranked.Rich (C.table z k) (C.book d z k) (d z).2.2.1 (C.threshold.val z k) (C.limit z) :=
  (Replay.Ranked.rich (C.table z k) _ (C.positive z) (C.mask.covers m z)
    (C.mask.enough z)).shrink (C.threshold.le z k)

noncomputable def plans : Plans m q (fun z ↦ C.count z + 1) :=
  fun z k ↦ (C.book d z k).groups (Varying.positive q z) k (C.threshold.val z k) (d z).2.2.1

noncomputable def code : Classifiers (C.plans d) :=
  fun z k ↦ (C.book d z k).classifier (Varying.positive q z) k (C.threshold.val z k) (d z).2.2.1

theorem cheap (pm : PolyBound m) (pq : PolyBound q) : Cheap (C.code d) :=
  let pn := Wide.Correct.count_poly pm pq (poly_height pq)
  ⟨_,(Deck.fee_poly pq pn (C.count_poly pm pq)).add (PolyBound.const 4),
    fun z k _ ↦ (C.book d z k).within (Varying.positive q z) k (C.threshold.val z k) (d z).2.2.1⟩

theorem deep : Deep (C.plans d) (height q) d :=
  fun z k _ _ ↦ (C.book d z k).deep (Varying.positive q z) k (C.threshold.val z k) (d z).2.2.1

end RankGuide

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
