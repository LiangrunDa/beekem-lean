module

public import Proofs.BeeKEM.PPT.Frontier.Layout
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.OneKey.Meter (Input peer key)
open ComputableInPolyTime

def assembleWords (c : Local) : (Nat × Nat) × (Word × (Word × Word)) → Word × Word :=
  fun x ↦
    let challenge := (Decoder.pair Decoder.bits Decoder.bits).decode x.2.1
    let publicKeys := (Decoder.pair Decoder.bits Decoder.bits).decode challenge.1
    let peers := (Decoder.list Decoder.bits).decode x.2.2.1
    let ideal := (Decoder.list Decoder.bits).decode x.2.2.2
    let row := fun j ↦ (Decoder.pair Decoder.bits Decoder.bits).decode (peers.getD j [])
    let indices := List.range peers.length
    let publics := indices.map fun j ↦ if j = x.1.2 then publicKeys.2 else (row j).1
    let keys := indices.map fun j ↦ if j = x.1.2 then challenge.2 else
      if x.1.2 ≤ j then c.share (x.1.1,publicKeys.1,(row j).2) else ideal.getD j []
    (frame (publicKeys.1,encList encBits publics),encList encBits keys)

private theorem unframe (u v : Word) :
    (Decoder.pair Decoder.bits Decoder.bits).decode (frame (u,v)) = (u,v) :=
  (Decoder.pair Decoder.bits Decoder.bits).decode_enc (u,v)

private theorem read_row {n : Nat} (f : Fin n → Word) (j : Fin n) :
    (List.ofFn f).getD j.val [] = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem tabulate {n : Nat} {f : Nat → Word} {g : Fin n → Word}
    (same : ∀ j : Fin n, f j.val = g j) :
    (List.range n).map f = List.ofFn g := by
  refine List.ext_getElem (by simp) ?_
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact same ⟨j, by simpa using h₂⟩

variable {P : Nat → Suite} {bits : Nat → Nat}
    {S : Setup P bits} {W : Wire P} {c : Local}

theorem assembleWords_value (share : ShareCorrect S W c) (z N i : Nat) {U : Type}
    (t : Batch.Tape (P z) U N) (y : Input (P z)) :
    assembleWords c ((z,i),(Wire.keyInput S W frame z y,
      encList encBits (List.ofFn (fun j ↦ frame (W.pk z (t.2.1.2 j).1,
        message S z (t.2.1.2 j).2))),
      encList encBits (List.ofFn (fun j ↦ List.ofFn (S.enc z (t.2.2.1 j)))))) =
    (frame (W.pk z y.focus,encList encBits (List.ofFn fun j ↦ W.pk z (peer i t y j))),
      encList encBits (List.ofFn fun j ↦ List.ofFn (S.enc z (key i t y j)))) := by
  simp only [assembleWords, Wire.keyInput, unframe, Decoder.decode_enc, List.length_ofFn]
  refine congrArg₂ (fun a b ↦ (frame (W.pk z y.focus,encList encBits a),encList encBits b))
    (tabulate ?_) (tabulate ?_)
  · intro j
    simp only [read_row, unframe, peer]
    split <;> rfl
  · intro j
    simp only [read_row, unframe, key]
    split
    · rfl
    split
    · exact share z y.focus (t.2.1.2 j).2
    · rfl

theorem assembleWords_time (time : LocalTime c) :
    ComputableInPolyTime (assembleWords c)
      (encProd (encProd encUnary encNat) (encProd encBits (encProd encBits encBits)))
      (encProd encBits encBits) := by
  let fields := encProd encBits (encProd encBits encBits)
  let input := encProd (encProd encUnary encNat) fields
  have numbers := ComputableInPolyTime.fst (encProd encUnary encNat) fields
  have z := (ComputableInPolyTime.fst encUnary encNat).comp numbers
  have i := (ComputableInPolyTime.snd encUnary encNat).comp numbers
  have data := ComputableInPolyTime.snd (encProd encUnary encNat) fields
  have arrays := (ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp data
  have left := ComputableInPolyTime.fst encBits encBits
  have right := ComputableInPolyTime.snd encBits encBits
  have splitWord := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have splitArray := (Decoder.list Decoder.bits).computableInPolyTime
  have challenge := splitWord.comp ((ComputableInPolyTime.fst encBits
    (encProd encBits encBits)).comp data)
  have publicKeys := splitWord.comp (left.comp challenge)
  have focus := left.comp publicKeys
  have peers := splitArray.comp (left.comp arrays)
  have ideal := splitArray.comp (right.comp arrays)
  have positions := unary_range' (length_list' peers)
  have base := ComputableInPolyTime.fst input encUnary
  have j := ComputableInPolyTime.snd input encUnary
  have digit := unary_to_binary.comp j
  have hit := digit.decide_eq' (i.comp base)
  have later := binary_le' (i.comp base) digit
  have row := splitWord.comp (listGetDWithInput (peers.comp base) j [])
  have publicAt := hit.ite_decide ((right.comp publicKeys).comp base) (left.comp row)
  have shared := time.share.comp ((z.comp base).prod ((focus.comp base).prod (right.comp row)))
  have localKey := later.ite_decide shared (listGetDWithInput (ideal.comp base) j [])
  have keyAt := hit.ite_decide ((right.comp challenge).comp base) localKey
  have publics := mapWith publicAt id' positions
  have keys := mapWith keyAt id' positions
  exact ((focus.prod publics).prod keys).of_enc_eq fun _ ↦ rfl

end Proofs.BeeKEM.Security.PPT.Frontier
