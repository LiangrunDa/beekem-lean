import Scratch.BeeKEMPPT.PadBlindLaw
import Scratch.BeeKEMPPT.Research.fresh_probability.TrialTrace

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

open Finset PPT.Frontier.Fields
open TrialTrace (retry)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open Live.Wide.Select.Lottery (Retry.mean)
variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

variable (u : ℕ → ℕ)

def independent (D N u : ℕ → ℕ) (A : Projection.Stages σ) : PPT.Reader := fun a ↦
  let z := a.1.1
  let w := a.1.2
  let x := a.2.take (u z)
  let d := a.2.drop (u z)
  Projection.score A z (D z) (N z) x
    (right (left w),left (left w),left d,right w)

theorem independent_time (ht : Projection.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hu : ComputableInPolyTime u encUnary encUnary) :
    ConditionalHKR.Fast (independent D N u A) := by
  let e := encProd (encProd encUnary encBits) encBits
  have inp : ComputableInPolyTime (@id ((ℕ × Word) × Word)) e e := id'
  have z := inp.fst'.fst'
  have w := inp.fst'.snd'
  exact Projection.score_time ht z (hD.comp z) (hN.comp z) (take_time inp.snd' (hu.comp z))
    (right_time (left_time w)) (left_time (left_time w))
    (left_time (Product.Machine.skip_time inp.snd' (hu.comp z))) (right_time w)

theorem independent_gap (S : Setup P bits) (W : Wire P) (D N : ℕ → ℕ) (A : Projection.Stages σ)
    (z n : ℕ) (x : Tape S z) (h : Bits (u z + n*bits z)) :
    let a := cut (u z) (n*bits z) h
    ConditionalHKR.gap S W (independent D N u A) z (rank _ x) (List.ofFn h) =
      base S W A D N z n (List.ofFn a.1) x (vector n (bits z) a.2) := by
  dsimp only [ConditionalHKR.gap,base]
  rw [retry,retry _ (fun j ↦ Retry.mean fun k ↦ Tally.point
    (ConditionalHKR.trial S W _ z (rank _ x) (List.ofFn h) false j k)),← expect_sub_distrib]
  refine expect_congr rfl fun y _ ↦ ?_
  rw [retry,retry]
  have eq := opposite z x y
  unfold pair at eq
  have e (d : Bits (n*bits z)) : tailWord n (bits z) (vector n (bits z) d) = List.ofFn d := by
    change List.ofFn ((vector n (bits z)).symm (vector n (bits z) d)) = _
    rw [Equiv.symm_apply_apply]
  simp only [ConditionalHKR.trial,Copies.pairAt,ConditionalHKR.tape,
    Equiv.symm_apply_apply,independent,left_pair,right_pair,Tally.point,
    KeyLaw.split_left,KeyLaw.split_right,eq,ite_true,ite_eq_right (by decide : ¬ false = true),Fintype.expect_const,
    Record.contrast,Projection.read,e,pair,Setup.enc]

def aux (bits copies u : ℕ → ℕ) (z : ℕ) := u z + copies z * bits z

theorem reference_eq (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ)
    (A : Projection.Stages σ) (z : ℕ) :
    ConditionalHKR.energy S W (aux bits copies u) (independent D N u A) z =
      reference S W A D N u z (copies z) := by
  unfold ConditionalHKR.energy reference aux
  rw [retry]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [retry]
  simp only [ConditionalHKR.tape,Equiv.symm_apply_apply,independent_gap]
  let f := fun ω : Bits (u z) ↦ fun d : Tail (copies z) (bits z) ↦
    (base S W A D N z (copies z) (List.ofFn ω) x d)^2
  refine (cut_mean (a := u z) (b := copies z * bits z)
    (fun a ↦ f a.1 (vector (copies z) (bits z) a.2))).trans ?_
  exact expect_congr rfl fun a _ ↦ Fintype.expect_equiv
    (vector (copies z) (bits z)) _ (f a) fun _ ↦ rfl

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem bulk_from_hkr (p : Inputs S W m q r) (hk : HKR S W) (ht : Projection.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hu : ComputableInPolyTime u encUnary encUnary)
    (H : ∀ z, Payload (P z) (copies z) (bits z)) :
    Crypto.Negligible (fun z ↦ ‖bulk (setup S H) (wire S H W) (lifted bits D N copies A) u z‖₊) := by
  have ha : ComputableInPolyTime (aux bits copies u) encUnary encUnary :=
    unary_add' hu (unary_mul' hn p.size.secret)
  obtain ⟨ε,h,he⟩ := ConditionalHKR.conditional_square p hk ha (independent_time u ht hD hN hu)
  refine Crypto.negligible_of_le h fun z ↦ ?_
  apply NNReal.coe_le_coe.mp
  rw [coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ bulk _ _ _ _ z from
    expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ positive _ _ _ _ _),bulk_blind,he,reference_eq]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
