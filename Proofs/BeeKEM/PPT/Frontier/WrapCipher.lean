module

public import Proofs.BeeKEM.PPT.Frontier.Work

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live.Phase.Learning.Meter (Generator)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open Oracle Oracle.RandomBits

variable {P : Nat → Suite} {bits : Nat → Nat} {X : Nat → Type}

theorem CipherWork.compile {G : ∀ z, Generator (X z)} {src : Source G}
    {S : Setup P bits} {E : CTEncoding P} {F : ∀ z, Nat → X z → Atomic.Cipher (P z)}
    (work : CipherWork src S E F)
    (pad : ComputableInPolyTime (fun z ↦ message S z (S.fill z)) encUnary encBits) :
    CipherBody S E (programs G F) := by
  obtain ⟨f,g,tf,tg,request,reply⟩ := work
  let prepare : Nat → Prepare := fun k x ↦
    (if ofBits x.2 < (G x.1).width then
      f ((x.1,k),src.read (x.1,ofBits x.2))
    else (message S x.1 (S.fill x.1),message S x.1 (S.fill x.1)),x.2)
  let resume : Nat → Finish := fun k x ↦ src.wrap g k ((x.1,x.2.2),x.2.1)
  refine ⟨prepare,resume,⟨src.count_time F,?_,?_⟩,fun k ↦ ⟨?_,?_⟩⟩
  · have front := ComputableInPolyTime.fst (encProd encUnary encUnary) encBits
    have z := (ComputableInPolyTime.fst encUnary encUnary).comp front
    have tape := ComputableInPolyTime.snd (encProd encUnary encUnary) encBits
    have j := ComputableInPolyTime.bitsToNat.comp tape
    have ok := ComputableInPolyTime.binary_lt' j (src.size.comp z)
    have get := src.time.comp (z.prod j)
    have fill := pad.comp z
    exact (ok.ite_decide (tf.comp (front.prod get)) (fill.prod fill)).prod tape
  · have front := ComputableInPolyTime.fst (encProd encUnary encUnary) (encProd encBits encBits)
    have back := ComputableInPolyTime.snd (encProd encUnary encUnary) (encProd encBits encBits)
    have tape := (ComputableInPolyTime.fst encBits encBits).comp back
    have ct := (ComputableInPolyTime.snd encBits encBits).comp back
    exact (src.wrap_time tg).comp ((front.prod ct).prod tape)
  · intro z t
    change IdealSecret.Bits (Nat.clog 2 (G z).width) at t
    dsimp only [prepare, messages, atIndex, programs]
    erw [rank_word t, Oracle.RandomBits.value (G z) (F z k) t]
    by_cases hi : (rank _ t).val < (G z).width
    · rw [ite_eq_left hi, dite_eq_left hi, src.value z ⟨_,hi⟩]
      exact request z k ⟨_,hi⟩
    · rw [ite_eq_right hi, dite_eq_right hi]
  · intro z t y
    change IdealSecret.Bits (Nat.clog 2 (G z).width) at t
    dsimp only [resume, prepare, Source.wrap, verdict, atIndex, programs]
    erw [rank_word t, Oracle.RandomBits.value (G z) (F z k) t]
    by_cases hi : (rank _ t).val < (G z).width
    · rw [ite_eq_left hi, dite_eq_left hi, src.value z ⟨_,hi⟩]
      rw [reply z k ⟨_,hi⟩ y]
      cases h : (F z k ((G z).get ⟨_,hi⟩)).value <;> simp [bitOf, h]
    · rw [ite_eq_right hi, dite_eq_right hi]

end Proofs.BeeKEM.Security.PPT.Frontier
