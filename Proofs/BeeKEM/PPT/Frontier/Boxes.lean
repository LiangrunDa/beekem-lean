module

public import Proofs.BeeKEM.PPT.Frontier.Layout
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.Single.Meter (boxes boxes_value)
open ComputableInPolyTime

variable {P : Nat → Suite} {bits : Nat → Nat}

abbrev Seal := ((Nat × Word) × Word) × Word → Word

def SealCorrect (S : Setup P bits) (W : Wire P) (coin : CoinCodec S) («seal» : Seal) : Prop :=
  ∀ z x k t, «seal» (((z,message S z x),List.ofFn (S.enc z k)),coin.code z t) =
    W.ct z ((P z).enc k x t)

def SealTime («seal» : Seal) : Prop :=
  ComputableInPolyTime «seal» (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits

def boxWords («seal» : Seal) : ((Nat × Nat) × (Word × Word)) × (Word × Word) → Word :=
  fun x ↦
    let arrays := (Decoder.pair Decoder.bits Decoder.bits).decode x.2.2
    let keys := (Decoder.list Decoder.bits).decode arrays.1
    let coins := (Decoder.list Decoder.bits).decode arrays.2
    encList encBits ((List.range keys.length).map fun j ↦
      if j = x.1.1.2 then x.2.1 else
        let msg := if x.1.1.2 ≤ j then x.1.2.2 else x.1.2.1
        «seal» (((x.1.1.1,msg),keys.getD j []),coins.getD j []))

variable {S : Setup P bits} {W : Wire P} {coin : CoinCodec S} {«seal» : Seal}

theorem boxWords_value (ok : SealCorrect S W coin «seal») (z N i : Nat) {U : Type}
    (t : Oracle.CipherSample (P z) U N) (l r : (P z).SK) (y : (P z).CT) :
    boxWords «seal» (((z,i),(message S z r,message S z l)),(W.ct z y,
      frame (encList encBits (List.ofFn fun j ↦ List.ofFn (S.enc z (t.2.1 j))),
        encList encBits (List.ofFn fun j ↦ coin.code z (t.2.2 j))))) =
    encList encBits (List.ofFn fun j ↦ W.ct z ((boxes i t l r y).value j)) := by
  simp only [boxWords, frame, Decoder.decode_enc, List.length_ofFn, boxes_value]
  apply congrArg (encList encBits)
  refine List.ext_getElem (by simp) ?_
  intro j h₁ h₂
  have hj : j < N := by simpa using h₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_ofFn]
  split
  · rfl
  split
  · exact ok z l _ _
  · exact ok z r _ _

theorem boxWords_time (time : SealTime «seal») :
    ComputableInPolyTime (boxWords «seal»)
      (encProd (encProd (encProd encUnary encNat) (encProd encBits encBits))
        (encProd encBits encBits)) encBits := by
  let pair := encProd encBits encBits
  let front := encProd (encProd encUnary encNat) pair
  let input := encProd front pair
  have first := ComputableInPolyTime.fst front pair
  have last := ComputableInPolyTime.snd front pair
  have nums := (ComputableInPolyTime.fst (encProd encUnary encNat) pair).comp first
  have z := (ComputableInPolyTime.fst encUnary encNat).comp nums
  have i := (ComputableInPolyTime.snd encUnary encNat).comp nums
  have msgs := (ComputableInPolyTime.snd (encProd encUnary encNat) pair).comp first
  have left := ComputableInPolyTime.fst encBits encBits
  have right := ComputableInPolyTime.snd encBits encBits
  have arrays := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp (right.comp last)
  have read := (Decoder.list Decoder.bits).computableInPolyTime
  have keys := read.comp (left.comp arrays)
  have coins := read.comp (right.comp arrays)
  have positions := unary_range' (length_list' keys)
  have base := ComputableInPolyTime.fst input encUnary
  have j := ComputableInPolyTime.snd input encUnary
  have digit := unary_to_binary.comp j
  have hit := digit.decide_eq' (i.comp base)
  have later := binary_le' (i.comp base) digit
  have msg := later.ite_decide ((right.comp msgs).comp base) ((left.comp msgs).comp base)
  have key := listGetDWithInput (keys.comp base) j []
  have random := listGetDWithInput (coins.comp base) j []
  unfold SealTime at time
  have localBox := time.comp ((((z.comp base).prod msg).prod key).prod random)
  have box := hit.ite_decide ((left.comp last).comp base) localBox
  exact (mapWith box id' positions).of_enc_eq fun _ ↦ rfl

def sealLocal (coin : CoinCodec S) («seal» : Seal) (c : Local) : Local :=
  { c with encrypt := fun x ↦ «seal» (x.1,coin.write (x.1.1.1,x.2)) }

theorem sealLocal_encrypt (time : SealTime «seal») (ok : SealCorrect S W coin «seal») (c : Local) :
    EncryptCorrect S W (sealLocal coin «seal» c) ∧
    ComputableInPolyTime (sealLocal coin «seal» c).encrypt
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits := by
  constructor
  · intro z x k t
    dsimp only [sealLocal]
    rw [coin.value]
    simpa only [Setup.enc, Equiv.apply_symm_apply] using
      ok z x ((S.key z).symm k) ((S.coins z).run t).value
  · let front := encProd (encProd encUnary encBits) encBits
    have data := ComputableInPolyTime.fst front encBits
    have tape := ComputableInPolyTime.snd front encBits
    have z := (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst (encProd encUnary encBits) encBits).comp data)
    unfold SealTime at time
    exact time.comp (data.prod (coin.time.comp (z.prod tape)))

end Proofs.BeeKEM.Security.PPT.Frontier
