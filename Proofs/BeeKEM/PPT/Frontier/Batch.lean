module

public import Proofs.BeeKEM.PPT.Frontier.Assemble
public import Proofs.BeeKEM.PPT.Frontier.Boxes

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator)
open Flex.Machine (Address)
open Oracle Oracle.RandomBits
open ComputableInPolyTime

variable {P : Nat → Suite} {bits m q r Q n : Nat → Nat}
    {X : Nat → Type} {G : ∀ z, Generator (X z)} {S : Setup P bits} {W : Wire P}

def unpair : Word → Word × Word := (Decoder.pair Decoder.bits Decoder.bits).decode

theorem unpair_frame (x y : Word) : unpair (frame (x,y)) = (x,y) :=
  (Decoder.pair Decoder.bits Decoder.bits).decode_enc (x,y)

theorem unpair_time :
    ComputableInPolyTime unpair encBits (encProd encBits encBits) :=
  (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime

theorem frame_time :
    ComputableInPolyTime frame (encProd encBits encBits) encBits := of_eq fun _ ↦ rfl

def publicInput (W : Wire P) (z : Nat) {N : Nat} (y : Batch.Public (P z) N) :=
  frame (W.pk z y.focus,encList encBits (List.ofFn fun j ↦ W.pk z (y.peer j)))

def localInput (src : Source G) (W : Wire P) (z : Nat) {N : Nat} (a : Address)
    (s : X z) (y : Batch.Public (P z) N) :=
  frame (frame (encNat a.1, encNat a.2),frame (src.code z s,publicInput W z y))

def extras (p : Inputs S W m q r) (z : Nat) {N : Nat} (coins : Fin N → (P z).Coins)
    (keys : Fin N → (P z).DK) :=
  frame (encList encBits (List.ofFn fun j ↦ p.coin.code z (coins j)),
    encList encBits (List.ofFn fun j ↦ List.ofFn (S.enc z (keys j))))

abbrev BatchKey (P : Nat → Suite) (X : Nat → Type) (n : Nat → Nat) :=
  ∀ z, Nat → Address → X z → Batch.Public (P z) (n z) →
    (Fin (n z) → (P z).Coins) → (Fin (n z) → (P z).DK) → Cost.Tick Bool

def KeyBatch (p : Inputs S W m q r) (src : Source G) (F : BatchKey P X n) : Prop :=
  ∃ f, StepTime f ∧ ∀ z k a s y c u,
    f (((z,k),extras p z c u),localInput src W z a s y) = (F z k a s y c u).value

abbrev BatchSend (P : Nat → Suite) (X : Nat → Type) (n : Nat → Nat) :=
  ∀ z, Nat → Address → X z → Batch.Public (P z) (n z) → Single.Meter.BatchAsk (P z) (n z)

def queryPair (S : Setup P bits) (z : Nat) {N : Nat} (x : Single.Meter.BatchAsk (P z) N) :
    Word × Word :=
  match x.value with
  | none => (message S z (S.fill z),message S z (S.fill z))
  | some v => (message S z v.right,message S z v.left)

def queryBit {D : Suite} {N : Nat} (x : Single.Meter.BatchAsk D N) (cts : Fin N → D.CT) :
    Bool :=
  match x.value with
  | none => false
  | some v => (v.finish cts).value

abbrev First := (Nat × Nat) × Word → Word × Word
def FirstTime (f : First) : Prop :=
  ComputableInPolyTime f (encProd (encProd encUnary encUnary) encBits) (encProd encBits encBits)

def CipherBatch (S : Setup P bits) (W : Wire P) (src : Source G) (F : BatchSend P X n) : Prop :=
  ∃ (f : First) (g : Step), FirstTime f ∧ StepTime g ∧
    (∀ z k a s y, f ((z,k),localInput src W z a s y) = queryPair S z (F z k a s y)) ∧
    (∀ z k a s y (cts : Fin (n z) → (P z).CT), g (((z,k),encList encBits (List.ofFn fun j ↦ W.ct z (cts j))),
      localInput src W z a s y) = queryBit (F z k a s y) cts)

theorem key_position (S : Setup P bits) (G : ∀ z, Generator (X z)) (Q h n : Nat → Nat)
    (z : Nat) (pos : 0 < n z) (i : Fin (keySamples S.T G Q h n z).width) :
    ((keySamples S.T G Q h n z).get i).2.1 < n z := by
  change i.modNat.divNat.val < n z
  exact lt_of_lt_of_le i.modNat.divNat.isLt (max_le le_rfl pos)

theorem cipher_position (S : Setup P bits) (G : ∀ z, Generator (X z)) (Q h n : Nat → Nat)
    (z : Nat) (pos : 0 < n z) (i : Fin (cipherSamples S.T G Q h n z).width) :
    ((cipherSamples S.T G Q h n z).get i).2.1 < n z := by
  change i.modNat.divNat.val < n z
  exact lt_of_lt_of_le i.modNat.divNat.isLt (max_le le_rfl pos)

theorem size_positive (m q h : Nat → Nat) (z : Nat) : 0 < sizes m q h z := by
  exact Nat.add_pos_left (Nat.succ_pos _) _

end Proofs.BeeKEM.Security.PPT.Frontier
