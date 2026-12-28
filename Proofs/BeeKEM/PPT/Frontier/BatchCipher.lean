module

public import Proofs.BeeKEM.PPT.Frontier.Batch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator)
open Flex.Machine (Address)
open Oracle Oracle.RandomBits
open ComputableInPolyTime

variable {P : Nat → Suite} {bits m q r Q : Nat → Nat}
    {X : Nat → Type} {G : ∀ z, Generator (X z)} {S : Setup P bits} {W : Wire P}
    {box : Seal}

private def readCipher (w : Word) : Word × Nat × Word :=
  let top := unpair w
  let slot := unpair top.2
  let tape := unpair slot.2
  (frame (top.1,tape.1),ofBits slot.1,tape.2)

private theorem readCipher_time :
    ComputableInPolyTime readCipher encBits (encProd encBits (encProd encNat encBits)) := by
  have slot := unpair_time.comp unpair_time.snd'
  have tape := unpair_time.comp slot.snd'
  exact (frame_time.comp (unpair_time.fst'.prod tape.fst')).prod
    ((bitsToNat.comp slot.fst').prod tape.snd')

private def cipherRows (coin : CoinCodec S) (z : Nat) {U : Type} {N : Nat}
    (t : CipherSample (P z) U N) : Word :=
  frame (encList encBits (List.ofFn fun j ↦ List.ofFn (S.enc z (t.2.1 j))),
    encList encBits (List.ofFn fun j ↦ coin.code z (t.2.2 j)))

private theorem readCipher_value (p : Inputs S W m q r) (src : Source G)
    (pos : ComputableInPolyTime Q encUnary encNat) (z : Nat) (a : Address) (i : Nat)
    (t : CipherSample (P z) (X z) (sizes m q (Varying.height q) z)) :
    readCipher ((p.encrypted pos src).code z (a,i,t)) =
      (localInput src W z a t.1.1 (Single.publicView t),i,cipherRows p.coin z t) := by
  change readCipher (frame (frame (encNat a.1,encNat a.2),frame (encNat i,frame (
    frame (src.code z t.1.1,publicInput W z (Single.publicView t)),cipherRows p.coin z t)))) = _
  simp only [readCipher, unpair_frame, ofBits_encNat, localInput]

private def cipherFirst (f : First) : First :=
  fun x ↦ f (x.1,(readCipher x.2).1)

private def cipherLast (box : Seal) (f : First) (g : Step) : Step :=
  fun x ↦
    let a := readCipher x.2
    let msgs := f (x.1.1,a.1)
    let all := boxWords box (((x.1.1.1,a.2.1),msgs),(x.1.2,a.2.2))
    g ((x.1.1,all),a.1)

private theorem cipherFirst_time {f : First} (fast : FirstTime f) : FirstTime (cipherFirst f) := by
  unfold FirstTime at fast ⊢
  have front := ComputableInPolyTime.fst (encProd encUnary encUnary) encBits
  have back := ComputableInPolyTime.snd (encProd encUnary encUnary) encBits
  exact fast.comp (front.prod (readCipher_time.fst'.comp back))

private theorem cipherLast_time {f : First} {g : Step} (time : SealTime box)
    (first : FirstTime f) (last : StepTime g) : StepTime (cipherLast box f g) := by
  unfold FirstTime at first
  unfold StepTime at last ⊢
  let front := encProd (encProd encUnary encUnary) encBits
  have args := ComputableInPolyTime.fst front encBits
  have data := readCipher_time.comp (ComputableInPolyTime.snd front encBits)
  have msgs := first.comp (args.fst'.prod data.fst')
  have all := (boxWords_time time).comp
    (((args.fst'.fst'.prod data.snd'.fst').prod msgs).prod (args.snd'.prod data.snd'.snd'))
  exact last.comp ((args.fst'.prod all).prod data.fst')

private theorem request_value (S : Setup P bits) (z : Nat) {N i : Nat} {U : Type}
    (t : CipherSample (P z) U N) (hi : i < N) (empty : Bool)
    (x : Single.Meter.BatchAsk (P z) N) :
    queryPair S z x = pairOf S z (Single.Meter.prepare i t empty x) := by
  cases h : x.value <;> simp [queryPair, pairOf, Single.Meter.prepare, hi, h]

private theorem reply_value {coin : CoinCodec S} (ok : SealCorrect S W coin box)
    (z : Nat) {N i : Nat} {U : Type} (t : CipherSample (P z) U N) (hi : i < N)
    (empty : Bool) (x : Single.Meter.BatchAsk (P z) N) (y : (P z).CT)
    (run : Word → Bool)
    (correct : ∀ cts : Fin N → (P z).CT,
      run (encList encBits (List.ofFn fun j ↦ W.ct z (cts j))) = queryBit x cts) :
    run (boxWords box (((z,i),queryPair S z x),(W.ct z y,cipherRows coin z t))) =
      bitOf (Single.Meter.prepare i t empty x) y := by
  cases h : x.value with
  | none =>
    simp only [queryPair, h, cipherRows]
    rw [boxWords_value ok z N i t (S.fill z) (S.fill z) y, correct]
    simp [queryBit, bitOf, Single.Meter.prepare, hi, h]
  | some v =>
    simp only [queryPair, h, cipherRows]
    rw [boxWords_value ok z N i t v.left v.right y, correct]
    simp [queryBit, bitOf, Single.Meter.prepare, hi, h]

theorem CipherBatch.single {p : Inputs S W m q r} {src : Source G}
    {F : BatchSend P X (sizes m q (Varying.height q))} {box : Seal}
    (work : CipherBatch S W src F) (time : SealTime box) (ok : SealCorrect S W p.coin box)
    (pos : ComputableInPolyTime Q encUnary encNat) (empty : Nat → Nat → Address → Bool) :
    CipherWork (p.encrypted pos src) S W.ciphertext
      (fun z k x ↦ Single.Meter.prepare x.2.1 x.2.2 (empty z k x.1)
        (F z k x.1 x.2.2.1.1 (Single.publicView x.2.2))) := by
  obtain ⟨f,g,tf,tg,request,reply⟩ := work
  refine ⟨cipherFirst f,cipherLast box f g,cipherFirst_time tf,cipherLast_time time tf tg,?_,?_⟩
  · intro z k j
    let x := (cipherSamples S.T G Q (Varying.height q) (sizes m q (Varying.height q)) z).get j
    have hi : x.2.1 < sizes m q (Varying.height q) z :=
      cipher_position S G Q _ _ z (size_positive _ _ _ z) j
    change cipherFirst f ((z,k),(p.encrypted pos src).code z (x.1,x.2.1,x.2.2)) = _
    simp only [cipherFirst, readCipher_value, request]
    exact request_value S z x.2.2 hi (empty z k x.1) _
  · intro z k j y
    let x := (cipherSamples S.T G Q (Varying.height q) (sizes m q (Varying.height q)) z).get j
    have hi : x.2.1 < sizes m q (Varying.height q) z :=
      cipher_position S G Q _ _ z (size_positive _ _ _ z) j
    change cipherLast box f g (((z,k),W.ct z y),(p.encrypted pos src).code z (x.1,x.2.1,x.2.2)) = _
    simp only [cipherLast, readCipher_value, request]
    exact reply_value ok z x.2.2 hi (empty z k x.1) _ y
      (fun cts ↦ g (((z,k),cts),localInput src W z x.1 x.2.2.1.1 (Single.publicView x.2.2)))
      (reply z k x.1 x.2.2.1.1 (Single.publicView x.2.2))

end Proofs.BeeKEM.Security.PPT.Frontier
