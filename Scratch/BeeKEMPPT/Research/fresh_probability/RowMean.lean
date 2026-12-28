import Scratch.BeeKEMPPT.Research.fresh_probability.TrialTrace

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.RowMean

open IdealSecret PPT PPT.Frontier Cslib Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open scoped BigOperators

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 520000

variable {P : ℕ → Suite} {bits m q r L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

def length (q L : ℕ → ℕ) (z : ℕ) := Indexed.digits (q z) + L z

def family (q : ℕ → ℕ) (A : Indexed.Family σ) : Indexed.Family (Word × σ) :=
  fun k _ ↦ {
    plan := fun x ↦
      let d := Indexed.digits (q x.1)
      let w := x.2.1.take d
      let t := (A k (Indexed.slot (q x.1) w)).plan (x.1, x.2.1.drop d, x.2.2)
      ((w,t.1),t.2)
    run := fun x ↦
      let w := x.2.1.1
      if w.length = Indexed.digits (q x.1) ∧ ofBits w ≤ q x.1 then
        (A k (Indexed.slot (q x.1) w)).run (x.1, x.2.1.2, x.2.2)
      else false }

theorem length_time (hq : ComputableInPolyTime q encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (length q L) encUnary encUnary :=
  unary_add' (Indexed.digits_time hq) hL

theorem time (ht : Indexed.Time s A) (hq : ComputableInPolyTime q encUnary encUnary) :
    Indexed.Time (encProd encBits s) (family q A) := by
  constructor
  · let e := encProd Indexed.indices (encProd encUnary (encProd encBits (encProd encBits encBits)))
    have x : ComputableInPolyTime (@id ((ℕ × ℕ) × ℕ × Word × Word × Word)) e e := id'
    have z := x.snd'.fst'
    have b := hq.comp z
    have d := Indexed.digits_time b
    have w := take_time x.snd'.snd'.fst' d
    have tail := Machine.skip_time x.snd'.snd'.fst' d
    have idx := x.fst'.fst'.prod (binary_min_unary' b (bitsToNat.comp w))
    have t := ht.plan.comp (idx.prod (z.prod (tail.prod x.snd'.snd'.snd')))
    exact (w.prod t.fst').prod t.snd'
  · let tail := encProd encBits (encProd encBits (encProd encBits encBits))
    let e := encProd Indexed.indices (encProd encUnary (encProd (encProd encBits s) tail))
    have x : ComputableInPolyTime
        (@id ((ℕ × ℕ) × ℕ × (Word × σ) × Word × Word × Word × Word)) e e := id'
    have z := x.snd'.fst'
    have b := hq.comp z
    have w := x.snd'.snd'.fst'.fst'
    have j := bitsToNat.comp w
    have ok := decide_and ((length_bits.comp w).decide_eq' (Indexed.digits_time b))
      (binary_le' j (unary_to_binary.comp b))
    have idx := x.fst'.fst'.prod (binary_min_unary' b j)
    have v := ht.run.comp (idx.prod (z.prod (x.snd'.snd'.fst'.snd'.prod x.snd'.snd'.snd')))
    exact ok.ite_decide v (.const false)

private theorem gap (p : Inputs S W m q r) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (z k i : ℕ) (hd : 0 < N z → 0 < D z) (t : Word) :
    let d := Indexed.digits (q z)
    let w := t.take d
    Projection.gap S W D N (family q A k i) z t hd =
      if w.length = d ∧ ofBits w ≤ q z then
        Projection.gap S W D N (A k (ofBits w)) z (t.drop d) hd
      else 0 := by
  dsimp only
  rw [← Indexed.refTape_law p, ← Indexed.refTape_law p]
  split
  next ok =>
    refine expect_congr rfl fun u _ ↦ ?_
    simp only [Indexed.reference, Projection.score, family, ite_eq_left ok, Indexed.slot,
      min_eq_right ok.2]
  next bad =>
    simp only [Indexed.reference, Projection.score, family, ite_eq_right bad, Indexed.diff,
      sub_self, Fintype.expect_const]

theorem mean (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ)
    (z k i : ℕ) (hd : 0 < N z → 0 < D z) :
    Projection.mean S W D N (family q A k i) (length q L) z hd =
      diagonal S W D N q L A z k / (2 ^ Indexed.digits (q z) : ℝ) := by
  let d := Indexed.digits (q z)
  let f := fun w u : Word ↦ if w.length = d ∧ ofBits w ≤ q z then
    Projection.gap S W D N (A k (ofBits w)) z u hd else 0
  unfold Projection.mean
  simp_rw [gap p D N A z k i hd]
  refine (Indexed.two d (L z) f).trans ?_
  have diag : diagonal S W D N q L A z k =
      ∑ j : Live.Wide.Slot (q z), Projection.mean S W D N (A k j.val) L z hd :=
    diagonal_eq p (fun _ ↦ D z) (fun _ ↦ N z) L A (fun _ ↦ hd) z k
  rw [diag, Fintype.expect_eq_sum_div_card, IdealSecret.card, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  have bound : q z + 1 ≤ 2 ^ d :=
    le_trans (Nat.le_succ (q z + 1)) (lt_dyadicSize (q z + 2)).le
  refine Eq.trans ?_ (KeyLaw.padded_sum bound
    (fun j ↦ Projection.mean S W D N (A k j.val) L z hd))
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : (rank d a).val < q z + 1
  · simp only [f, List.length_ofFn, rank_word, true_and,
      ite_eq_left (Nat.le_of_lt_succ h), dite_eq_left h, Projection.mean]
  · simp only [f, List.length_ofFn, rank_word, true_and,
      ite_eq_right (mt Nat.lt_succ_of_le h), dite_eq_right h, Fintype.expect_const]

theorem square (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) :
    Projection.mean S W D N (Indexed.calibrate p D N (length q L) (family q A))
      (Indexed.size S D N q (length q L)) z hd =
      𝔼 x : Bits (Indexed.digits (q z)),
        (diagonal S W D N q L A z (Indexed.window (q z) (List.ofFn x)) /
          (2 ^ Indexed.digits (q z) : ℝ)) ^ 2 := by
  rw [Indexed.square]
  simp only [mean p D N L A z, Fintype.expect_const]

#print axioms length_time
#print axioms time
#print axioms mean
#print axioms square

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.RowMean
end
