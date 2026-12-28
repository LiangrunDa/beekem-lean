import Scratch.BeeKEMPPT.PadCalibrate
noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r u : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (T : Test → Bool)

open Finset

variable (z : ℕ) (k j : Bits (bits z)) (x : Tape S z) (t : Coins S z)

def signed (S : Setup P bits) (W : Wire P) (T : Test → Bool) (z : ℕ) (ω : Word)
    (k j : Bits (bits z)) (x : Tape S z) (t : Coins S z)
    (y : Tape S z) (v : Bits (bits z)) :=
  let g := observe S W T z ω (key S z j) (pair S z x).1 (pair S z y).1 (box S z k x t)
  g ((P z).share (pair S z y).1 (pair S z x).2) - g (key S z v)

theorem bias_eq (ω : Word) :
    bias S W T z ω k j x t = 𝔼 y, 𝔼 v, signed S W T z ω k j x t y v := by
  unfold bias signed along value
  simp only [expect_sub_distrib,Fintype.expect_const,key,box]

theorem signed_sq (h : Bits (extra S u z)) (y : Tape S z) (v : Bits (bits z)) :
    let a := cut (u z) ((S.pairs z).length + bits z) h
    let b := cut (S.pairs z).length (bits z) a.2
    let r := signed S W T z (List.ofFn a.1) k j x t
    signed S W (squared p T u) z (List.ofFn h) k j x t y v =
      r b.1 b.2 * r y v := by
  let a := cut (u z) ((S.pairs z).length + bits z) h
  let b := cut (S.pairs z).length (bits z) a.2
  let make := fun (i : Tape S z) (s : (P z).DK) ↦
    T (z,List.ofFn a.1,List.ofFn (S.enc z (key S z j)),W.pk z (pair S z x).1,
       W.pk z (pair S z i).1,W.ct z (box S z k x t),List.ofFn (S.enc z s))
  let real := fun i ↦ make i ((P z).share (pair S z i).1 (pair S z x).2)
  have eq (i : Tape S z) (s : (P z).DK) :
      observe S W (squared p T u) z (List.ofFn h) (key S z j)
        (pair S z x).1 (pair S z i).1 (box S z k x t) s =
      Indexed.value (Indexed.orient (real b.1,make b.1 (key S z b.2)) (make i s)) := by
    change Indexed.value (squared p T u (z,List.ofFn h,List.ofFn (S.enc z (key S z j)),
      W.pk z (pair S z x).1,W.pk z (pair S z i).1,W.ct z (box S z k x t),
      List.ofFn (S.enc z s))) = _
    apply congrArg Indexed.value
    have e₁ : (List.ofFn h).take (u z) = List.ofFn a.1 :=
      KeyLaw.split_left (a := u z) (b := (S.pairs z).length + bits z) h
    have e₂ : (List.ofFn h).drop (u z) = List.ofFn a.2 :=
      KeyLaw.split_right (a := u z) (b := (S.pairs z).length + bits z) h
    have e₃ : (List.ofFn a.2).take (S.pairs z).length = List.ofFn b.1 :=
      KeyLaw.split_left (a := (S.pairs z).length) (b := bits z) _
    have e₄ : (List.ofFn a.2).drop (S.pairs z).length = List.ofFn b.2 :=
      KeyLaw.split_right (a := (S.pairs z).length) (b := bits z) _
    have sw := opposite z x b.1
    unfold pair at sw
    simp only [squared,splitTest,e₁,e₂,e₃,e₄,p.good.keys z,p.good.share z,real,make,
      Setup.enc,key,Equiv.apply_symm_apply,pair,sw]
  dsimp only [signed]
  rw [eq,eq,Indexed.orient_diff]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
