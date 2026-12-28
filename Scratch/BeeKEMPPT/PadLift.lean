import Scratch.BeeKEMPPT.PadExperiment

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

open Record

def direct (n b : ℕ) (j p q ct v : Word) : Word × Word × Word × Word :=
  (Fields.get q 0,Fields.get p 0,
    Fields.left ((j.drop (headWidth n b)).zipWith Bool.xor (Fields.right ct)),part b 0 v)

def lifted (bits D N copies : ℕ → ℕ) (A : Projection.Stages σ) (x : Test) : Bool :=
  let z := x.1
  let ω := x.2.1
  let j := x.2.2.1
  let p := x.2.2.2.1
  let label := x.2.2.2.2.1
  let ct := x.2.2.2.2.2.1
  let v := x.2.2.2.2.2.2
  Projection.score A z (D z) (N z) ω (direct (copies z) (bits z) j p label ct v)

theorem lifted_time (hb : ComputableInPolyTime bits encUnary encUnary)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hA : Projection.Time s A) :
    Time (lifted bits D N copies A) := by
  have a : ComputableInPolyTime (@id Test) code code := id'
  have z := a.fst'
  have ω := a.snd'.fst'
  have j := a.snd'.snd'.fst'
  have pub := a.snd'.snd'.snd'
  have values := pub.snd'.snd'
  have b := hb.comp z
  have t := Product.Machine.skip_time j (unary_add' b (unary_mul' (hn.comp z) b))
  have u := Fields.left_time (bitsZipWithInput Bool.xor t (Fields.right_time values.fst'))
  have g := (Fields.get_time pub.snd'.fst' (.const 0)).prod
    ((Fields.get_time pub.fst' (.const 0)).prod (u.prod (part_time b (.const 0) values.snd')))
  exact Projection.score_fields_time hA z (hD.comp z) (hN.comp z) ω g

def read {P : Suite} {n b c : ℕ} (e : P.DK ≃ Bits b) (coin : Bits c → P.Coins)
    (H : Payload P n b) (g : Record.Decode P n b) : Readout (Product.suite e coin H) :=
  fun j p q ct u ↦ g (q none) (p none) (shift j.2 ct.2) u.1.1

variable {H : ∀ z, Payload (P z) (copies z) (bits z)}

theorem direct_value (S : Setup P bits) (W : Wire P)
    (H : ∀ z, Payload (P z) (copies z) (bits z)) (z : ℕ)
    (j : Block (copies z) (bits z)) (p q : Public (P z) (copies z))
    (ct : Cipher (P z) (copies z) (bits z)) (v : Block (copies z) (bits z)) :
    direct (copies z) (bits z) (List.ofFn ((setup S H).enc z j))
      ((wire S H W).pk z p) ((wire S H W).pk z q) ((wire S H W).ct z ct)
      (List.ofFn ((setup S H).enc z v)) =
    (W.pk z (q none),W.pk z (p none),
      Fields.left (tailWord (copies z) (bits z) (shift j.2 ct.2)),List.ofFn v.1.1) := by
  refine Prod.ext (Padding.label _ q) (Prod.ext (Padding.label _ p)
    (Prod.ext ?_ (Padding.candidate v)))
  change Fields.left (((List.ofFn ((blocks (copies z) (bits z)).symm j)).drop
    (headWidth (copies z) (bits z))).zipWith Bool.xor
    (Fields.right (Fields.pair (wordArray (copies z) (W.ct z) ct.1)
      (tailWord (copies z) (bits z) ct.2)))) = _
  rw [Padding.tail_drop,Fields.right_pair]
  exact congrArg Fields.left (Product.Machine.tail_correct _ _)

theorem lifted_observe (S : Setup P bits) (W : Wire P)
    (H : ∀ z, Payload (P z) (copies z) (bits z))
    (A : Projection.Stages σ) (D N : ℕ → ℕ) (z : ℕ) (ω : Word) :
    observe (setup S H) (wire S H W) (lifted bits D N copies A) z ω =
      read (S.key z) (fun t ↦ ((S.coins z).run t).value) (H z)
        (Projection.read W A z (D z) (N z) (copies z) (bits z) ω) := by
  funext j p q ct v
  exact congrArg (fun g ↦ if Projection.score A z (D z) (N z) ω g then (1 : ℝ) else 0)
    (direct_value S W H z j p q ct v)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
