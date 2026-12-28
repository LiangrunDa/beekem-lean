module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredObserves
public import Proofs.BeeKEM.Security.CommonIntervalRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}

variable {Ω : Type} (D : Data (User m) Ω P n) (g : Transform Ω n)
    (B : Ω → Wide.Player P n m) {N : Nat} (J : Partition (q+1) N)
    (U : Fin N → Ω → Common.Access m) (k : Nat)

def Checked (q k lo hi : Nat) (use : Common.Access m) (v : Trace m) : Prop :=
  ∀ j : Wide.Slot q, Phase.target lo hi use v.log j →
    (rosterLeast v.dag v.log j).OutsideWallet v.log k

theorem checked_iff {lo hi : Nat} {use : Common.Access m} {v : Trace m} :
    Checked q k lo hi use v ↔ ∃ M : Mask m q, Phase.cover lo hi use k v M := by
  constructor
  · intro h
    exact ⟨greatest q k v,fun j hit ↦ greatest_row.mpr (h j hit),
      greatest_rostered q k v,greatest_wallet q k v⟩
  · rintro ⟨_,cover⟩ j hit
    exact rosterLeast_wallet cover.2.1 (cover.1 j hit) cover.2.2

theorem issue_iff {lo hi : Nat} {use : Common.Access m} {v : Trace m} :
    issue q k lo hi use v ↔ Game.Accept k true v ∧ ∃ j : Wide.Slot q,
      Phase.target lo hi use v.log j ∧ Scan.walletClear v.dag v.log k j = false := by
  rw [issue,← checked_iff k,Checked]
  simp only [Scan.walletClear,Bool.eq_false_iff,Ne,Scan.outsideWallet_iff]
  push Not
  rfl

def Registered (i : Fin N) (x : Ω) : Prop :=
  ∀ (y : Nat → Bits n) (b : Bool),
    let v := Public.visible ((D.derived g).game.run (B x) k
      (switch (boundary (J.left i) (J.right i) b)) (x,y))
    Game.Accept k true v → Checked q k (J.left i) (J.right i) (U i x) v

theorem Registered.of_protected (i : Fin N) (x : Ω)
    (ok : Protected D g (B x) q k (U i x) x) : Registered D g B J U k i x := by
  intro y b v score
  have le : boundary (J.left i) (J.right i) b ≤ q+1 := by
    simp only [boundary]
    split
    · exact (J.ord i).trans (J.le i)
    · exact J.le i
  obtain ⟨R,h⟩ := clear_iff.mp (ok _ le y score)
  exact (checked_iff k).mpr ⟨R,Phase.cover.of_valid _ _ h⟩

variable [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem value_zero (i : Fin N) (ok : ∀ᵐ x ∂μ, Registered D g B J U k i x) (b : Bool) :
    value D g B J U k μ i b = 0 := by
  have fst : MeasurePreserving Prod.fst (law μ (uniform n)) μ := measurePreserving_fst
  rw [value,measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
  exact (fst.quasiMeasurePreserving.ae ok).mono fun ω h hit ↦
    hit.2 ((checked_iff k).mp (h ω.2 b hit.1))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective
