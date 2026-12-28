module

public import Proofs.BeeKEM.PPT.Frontier.GaugeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open scoped NNReal

namespace Gauge

variable {P : Nat → Suite} {bits m q r N : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {f : Tally.Reader}

open Residual (Amount magnitude)
open scoped ENNReal

def span (q : Nat → Nat) (z : Nat) := dyadicSize (q z+2)

theorem span_pos (q : Nat → Nat) (z : Nat) : 0 < span q z := dyadicSize_pos _

theorem span_poly (pq : PolyBound q) : PolyBound (span q) := by
  obtain ⟨d,n,b⟩ := (PolyBound.const 2).mul ((pq.add (PolyBound.const 2)).add (PolyBound.const 1))
  exact ⟨d,n,fun z hz ↦ (dyadicSize_le _).trans (b z hz)⟩

noncomputable def energy (q : Nat → Nat) (X : Amount) (z : Nat) : ℝ :=
  (∑ i : Fin (span q z), (X z (index q z i.val))^2) / span q z

theorem peak (q : Nat → Nat) (X : Amount) (z : Nat) :
    ∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧ energy q X z ≤ X z k ^ 2 := by
  have pos := span_pos q z
  let score := fun i : Fin (span q z) ↦ X z (index q z i.val) ^ 2
  obtain ⟨j,_,large⟩ := Finset.exists_max_image Finset.univ score
    ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  refine ⟨_,index_pos q z j.val,index_le q z j.val,?_⟩
  apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < span q z)).mpr
  exact (Finset.sum_le_sum large).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,score,mul_comm])

theorem square_le (X : Amount) (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2) :
    X z k ^ 2 ≤ span q z * energy q X z := by
  have p : (0:ℝ) < span q z := by exact_mod_cast span_pos q z
  rw [energy,mul_div_cancel₀ _ p.ne']
  let j : Fin (span q z) := ⟨k-1,(Nat.sub_le _ _).trans_lt (le.trans_lt (lt_dyadicSize _))⟩
  have sw : index q z j.val = k := index_eq pos le
  simpa only [sw] using Finset.single_le_sum
    (f := fun i : Fin (span q z) ↦ (X z (index q z i.val)) ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

theorem energy_iff (pq : PolyBound q) (X : Amount) :
    Proofs.BeeKEM.Negligible (fun z ↦ ENNReal.ofReal (energy q X z)) ↔
      UniformSmall (magnitude (Family.cut q X)) := by
  constructor
  · intro small
    have major : UniformSmall (fun z _ ↦ (span q z : ℝ≥0∞) * ENNReal.ofReal (energy q X z)) :=
      ⟨_,small.mul_poly (span_poly pq),fun _ _ _ ↦ le_rfl⟩
    apply Family.small_of_square major
    intro z k pos
    have sq := square_le X z _ (clipped_pos q z pos) (clipped_le q z k)
    simpa only [magnitude,Family.cut,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
      ENNReal.ofReal_le_ofReal sq
  intro small d
  obtain ⟨n,b⟩ := small.accuracy d
  obtain ⟨m,c⟩ := small.accuracy 0
  refine ⟨max n m,fun z hz ↦ ?_⟩
  obtain ⟨k,pos,le,h⟩ := peak q X z
  have cut : clipped q z k = k := min_eq_left le
  have low : ENNReal.ofReal |X z k| ≤ 1 := by
    simpa only [magnitude,Family.cut,cut,pow_zero,one_mul] using c z (le_of_max_le_right hz) k pos
  have major : ENNReal.ofReal (energy q X z) ≤ ENNReal.ofReal |X z k| := by
    apply (ENNReal.ofReal_le_ofReal h).trans
    rw [← sq_abs,ENNReal.ofReal_pow (abs_nonneg _),pow_two]
    exact mul_le_of_le_one_right zero_le low
  apply (mul_le_mul_right major _).trans
  simpa only [magnitude,Family.cut,cut] using b z (le_of_max_le_left hz) k pos

end Gauge

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
