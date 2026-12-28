module

public import Proofs.BeeKEMVariants.D1.Simulation.Side
public import Proofs.BeeKEMVariants.D1.Wire.WireHead

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

def extract (y : Word) := right (right (right (right (right y))))
def pubCount (y : Word) := Inspect.qTag (right y)

def key (p : ℕ) (x : Word) := List.replicate (p-x.length) false ++ [true] ++ x

def recipient (p : ℕ) (y : Word) :=
  if left y = [true] then key p (right y) else []

def box (p : ℕ) (y : Word) :=
  if left y = [true] then key p (left (right y)) ++ right (right y) else []

def packet (p : ℕ) (y : Word) :=
  recipient p (left y) ++ box p (left (right y)) ++ box p (right (right y))

def payload (p : ℕ) (y : Word) :=
  (Fields.list (extract y)).flatMap fun u ↦ packet p (right u)

section Time

variable {X : Type} {e : X ↪ Word} {p : X → ℕ} {y : X → Word}

@[fun_prop] theorem extract_time (h : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ extract (y x)) e encBits :=
  right_time (right_time (right_time (right_time (right_time h))))

@[fun_prop] theorem pubCount_time (h : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ pubCount (y x)) e encUnary :=
  Inspect.qTag_time (right_time h)

@[fun_prop] theorem key_time (hp : ComputableInPolyTime p e encUnary)
    (h : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ key (p x) (y x)) e encBits := by
  have z := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate (unary_sub' hp (length_bits.comp h)) (.const false))
  exact bitsAppend (bitsAppend z (.const [true])) h

@[fun_prop] theorem recipient_time (hp : ComputableInPolyTime p e encUnary)
    (h : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ recipient (p x) (y x)) e encBits :=
  ((left_time h).decide_eq' (.const [true])).ite_decide (key_time hp (right_time h)) (.const [])

@[fun_prop] theorem box_time (hp : ComputableInPolyTime p e encUnary)
    (h : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ box (p x) (y x)) e encBits :=
  ((left_time h).decide_eq' (.const [true])).ite_decide
    (bitsAppend (key_time hp (left_time (right_time h))) (right_time (right_time h))) (.const [])

@[fun_prop] theorem packet_time (hp : ComputableInPolyTime p e encUnary)
    (h : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ packet (p x) (y x)) e encBits :=
  bitsAppend (bitsAppend (recipient_time hp (left_time h)) (box_time hp (left_time (right_time h))))
    (box_time hp (right_time (right_time h)))

@[fun_prop] theorem payload_time (hp : ComputableInPolyTime p e encUnary)
    (h : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ payload (p x) (y x)) e encBits := by
  have fst := ComputableInPolyTime.fst e encBits
  have snd := ComputableInPolyTime.snd e encBits
  have row := packet_time (hp.comp fst) (right_time snd)
  have rows := (Decoder.list Decoder.bits).computableInPolyTime.comp (extract_time h)
  exact (bits_encList_polyTime encBool).2.comp
    (flatMapWith ((bits_encList_polyTime encBool).1.comp row) id' rows)

end Time

variable (W : Wire P) (z p : ℕ)

theorem extract_eq (c : ℕ) (a : Stage.Entry M (P z).PK (Bits (bits z))) :
    extract (D1Port.replyCode S W z (.published c a)) = D1Port.patchCode W z a.patch := by
  simp only [extract,D1Port.replyCode,D1Port.published,D1Port.entryCode,D1Port.entryWord,
    D1Port.item,right_pair]

theorem pubCount_eq (c : ℕ) (a : Stage.Entry M (P z).PK (Bits (bits z))) :
    pubCount (D1Port.replyCode S W z (.published c a)) = c := by
  simp only [pubCount,Inspect.qTag,D1Port.replyCode,D1Port.published,
    D1Port.item,right_pair,left_pair,unaryWord_length]

theorem packet_eq {n : ℕ} (a : Controller.Packet (P z).PK (Bits n)) :
    packet p (D1Exec.packetCode W z a) =
      D1Wire.writePacket ((D1Wire.padded id p).along (W.pk z)) (D1Wire.words n) a := by
  simp only [packet,D1Exec.packetCode,left_pair,right_pair,D1Wire.writePacket]
  cases a.recipient <;> cases a.boxes false <;> cases a.boxes true <;>
    simp [recipient,box,D1Exec.optional,D1Exec.off,D1Exec.on,D1Exec.boxCode,
      left_pair,right_pair,key,D1Wire.encodeBox,D1Wire.Code.along,
      D1Wire.padded,D1Wire.words,D1Wire.fixed]

theorem payload_eq (c : ℕ) (a : Stage.Entry M (P z).PK (Bits (bits z))) :
    payload p (D1Port.replyCode S W z (.published c a)) =
      D1Wire.write ((D1Wire.padded id p).along (W.pk z)) (D1Wire.words (bits z)) a.patch := by
  rw [payload,extract_eq,D1Port.patchCode,Fields.list,Decoder.decode_enc,List.flatMap_map]
  simp only [D1Port.item,right_pair,packet_eq,D1Wire.write]

end BeeKEMVariants.Dynamic.Feedback
