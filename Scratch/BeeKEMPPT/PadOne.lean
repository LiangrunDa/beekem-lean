import Scratch.BeeKEMPPT.PadProjection

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

open Finset
variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

abbrev Saved := Word × Word × Word
abbrev saved : Saved ↪ Word := encProd encBits (encProd encBits encBits)

def one (Z : Scalar.Test → Bool) : Projection.Stages Saved where
  plan v := (v.2,[])
  run v :=
    let j := v.2.1
    let w := v.2.2
    Z (v.1,j.1, Fields.get j.2.2 0, Fields.get w.1 0,
        w.2.1,j.2.1,Fields.get w.2.2.1 0,w.2.2.2)

theorem one_time {Z : Scalar.Test → Bool} (hz : Scalar.Time Z) :
    Projection.Time saved (one Z) where
  plan := by
    unfold one saved
    fun_prop
  run := by
    unfold Scalar.Time Scalar.code at hz
    have a := @id' (ℕ × Saved × Word × Word × Word × Word)
      (encProd encUnary (encProd saved (encProd encBits (encProd encBits (encProd encBits encBits)))))
    have j := a.snd'.fst'
    have w := a.snd'.snd'
    exact hz.comp (a.fst'.prod (j.fst'.prod ((Fields.get_time j.snd'.snd' (.const 0)).prod
      ((Fields.get_time w.fst' (.const 0)).prod (w.snd'.fst'.prod (j.snd'.fst'.prod
      ((Fields.get_time w.snd'.snd'.fst' (.const 0)).prod w.snd'.snd'.snd')))))))

theorem get_zero (g : Fin 1 → Word) : Fields.get (Fields.arr g) 0 = g 0 :=
  Fields.get_arr g 0

theorem one_read (S : Setup P bits) (W : Wire P) (Z : Scalar.Test → Bool) (z : ℕ) (ω : Word)
    (coin : Bits (S.coins z).length → (P z).Coins)
    (a f p q : (P z).PK × (P z).SK) (t : Bits (S.coins z).length)
    (v : Bits (bits z)) :
    Record.chosen coin (Projection.model S W (one Z) z 1 1 ω id) q.1 p.1
      (fun _ ↦ a) (fun _ ↦ f) p.2 (fun _ ↦ t) v =
    Scalar.observe S W Z z ω a f.1 p.1 q.1
      ((P z).enc ((P z).share a.1 f.2) p.2 (coin t)) ((S.key z).symm v) := by
  simp only [Record.chosen,Projection.model,one,Scalar.observe,Fields.publicCode,
    Fields.cipherCode,get_zero,Record.pubs,Record.deliver,Function.comp_apply]
  simp only [Setup.enc,Equiv.apply_symm_apply]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
