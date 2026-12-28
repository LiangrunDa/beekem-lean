module

public import Proofs.BeeKEM.PPT.Frontier.PorchWalk

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers (Card cardEncoding)
open Intake

abbrev Input := Card × (Word × Word) × Word

def encoding := encProd cardEncoding (encProd (encProd encBits encBits) encBits)

def ready (x : Input) : Word :=
  clientInput x.1.1.1.1 x.1.1.2 x.2.1.1 (labelWord 0 x.2.1.2)

def reply (x : Input) (j : Nat) : Word :=
  labelWord 5 (localWord (viewCode ∅) 0 absent (encList encBits [])
    (encList encBits [pair (get x.2.1.2 j) (get x.2.2 j)]))

def room (x : Input) : Nat :=
  (ready x).length + (tab (len x.2.2) (reply x)).length

def cap (c d : Nat) (x : Input) : Nat := c * (room x + 1) ^ d + 3

theorem head_time : ComputableInPolyTime (fun x : Input ↦ x.1) encoding cardEncoding :=
  ComputableInPolyTime.fst cardEncoding (encProd (encProd encBits encBits) encBits)

theorem data_time : ComputableInPolyTime (fun x : Input ↦ x.2) encoding
    (encProd (encProd encBits encBits) encBits) :=
  ComputableInPolyTime.snd cardEncoding (encProd (encProd encBits encBits) encBits)

theorem ready_time : ComputableInPolyTime ready encoding encBits := by
  have z : ComputableInPolyTime (fun x : Input ↦ encUnary x.1.1.1.1) encoding encBits :=
    head_time.fst'.fst'.fst'.of_enc_eq fun _ ↦ rfl
  exact pair_time z (pair_time head_time.fst'.snd'
    (pair_time data_time.fst'.fst' (labelWord_time (.const 0) data_time.fst'.snd')))

theorem reply_time : ComputableInPolyTime (fun x : Input × Nat ↦ reply x.1 x.2)
    (encProd encoding encUnary) encBits := by
  have data := data_time.comp (ComputableInPolyTime.fst encoding encUnary)
  have j := ComputableInPolyTime.snd encoding encUnary
  have key := pair_time (get_time data.fst'.snd' j) (get_time data.snd' j)
  have one := (cons encBits).comp (key.prod (.const []))
  exact labelWord_time (.const 5) (localWord_time (.const (viewCode ∅)) (.const 0)
    (.const absent) (.const (encList encBits [])) (one.of_enc_eq fun _ ↦ rfl))

theorem room_time : ComputableInPolyTime room encoding encUnary :=
  unary_add' (length_bits.comp ready_time)
    (length_bits.comp (tab_time (f := reply) (len_time data_time.snd') reply_time))

theorem cap_time (c d : Nat) : ComputableInPolyTime (cap c d) encoding encUnary :=
  unary_add' (unary_mul' (.const c) ((unary_pow d).comp (unary_add' room_time (.const 1))))
    (.const 3)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def packet (S : Setup P bits) (W : Wire P) (t : Layers.Seat m q r)
    (ids : Wide.Slot (q t.z) → (P t.z).PK) (pk : User (m t.z) → (P t.z).PK)
    (sk : User (m t.z) → (P t.z).SK) : Input :=
  (Layers.card t,(publicCode W t.z ids,publicCode W t.z pk),arr fun j ↦ message S t.z (sk j))

variable (S W) (t : Layers.Seat m q r) (ids : Wide.Slot (q t.z) → (P t.z).PK)
    (pk : User (m t.z) → (P t.z).PK) (sk : User (m t.z) → (P t.z).SK)

theorem ready_value : ready (packet S W t ids pk sk) =
    (channel S W m).initial t.z (toss t.a) (publicCode W t.z ids) (.inl (.ready pk)) := rfl

theorem reply_value (j : User (m t.z)) : reply (packet S W t ids pk sk) j.val =
    (channel S W m).response t.z (blank pk sk j) := by
  simp only [reply, packet, publicCode, get_arr]
  rfl

theorem reply_short (j : User (m t.z)) :
    ((channel S W m).response t.z (blank pk sk j)).length ≤ room (packet S W t ids pk sk) := by
  rw [← reply_value S W t ids pk sk, room]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply MessageSize.entry
  refine List.mem_map.mpr ⟨j.val,List.mem_range.mpr ?_,rfl⟩
  rw [packet, len_arr]
  exact j.isLt

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
