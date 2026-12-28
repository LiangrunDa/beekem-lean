module

public import Proofs.BeeKEMVariants.D1.Wire.CodecField

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT Controller Stage

variable {α β σ τ : Type} {k : Code Word}

structure Part (α σ : Type) where
  code : α → Word
  tag : α → σ
  valid : α → Prop
  put : α → Word → Meter Word
  get : σ → Word → Meter (α × Word)
  rate : ℕ
  out : ∀ x, valid x → ∀ t, (put x t).val = code x ++ t
  back : ∀ x, valid x → ∀ t, (get (tag x) (code x ++ t)).val = (x,t)
  writeCost : ∀ x, valid x → ∀ t, (put x t).ticks ≤ rate*((code x).length+1)
  readCost : ∀ x, valid x → ∀ t, (get (tag x) (code x ++ t)).ticks ≤ rate*((code x).length+1)

namespace Part

def single (f : Field k) : Part Word Unit where
  code := k.write
  tag _ := ()
  valid := k.ok
  put := f.put
  get _ := f.get
  rate := 32
  out := f.write
  back := f.parse
  writeCost x h t := by rw [k.size x h]; exact f.output _ h _
  readCost x h t := by rw [k.size x h]; exact f.input _ h _

def pair (a : Part α σ) (b : Part β τ) : Part (α × β) (σ × τ) where
  code x := a.code x.1 ++ b.code x.2
  tag x := (a.tag x.1,b.tag x.2)
  valid x := a.valid x.1 ∧ b.valid x.2
  put x t :=
    let v := b.put x.2 t
    let w := a.put x.1 v.val
    ⟨w.val,w.ticks+v.ticks+6⟩
  get desc t :=
    let v := a.get desc.1 t
    let w := b.get desc.2 v.val.2
    ⟨((v.val.1,w.val.1),w.val.2),v.ticks+w.ticks+6⟩
  rate := a.rate+b.rate+6
  out x h t := by simp only [a.out _ h.1,b.out _ h.2,List.append_assoc]
  back x h t := by simp only [List.append_assoc,a.back _ h.1,b.back _ h.2]
  writeCost x h t := by
    rw [List.length_append]
    exact Engine.pair_rate (a.writeCost _ h.1 _) (b.writeCost _ h.2 _)
  readCost x h t := by
    simp only [List.length_append,List.append_assoc,a.back _ h.1]
    exact Engine.pair_rate (a.readCost _ h.1 _) (b.readCost _ h.2 _)

def optional (a : Part α σ) : Part (Option α) (Option σ) where
  code x := x.elim [] a.code
  tag x := x.map a.tag
  valid x := x.elim True a.valid
  put x t := match x with
    | none => ⟨t,2⟩
    | some y => let v := a.put y t; ⟨v.val,v.ticks+5⟩
  get d t := match d with
    | none => ⟨(none,t),2⟩
    | some p => let v := a.get p t; ⟨(some v.val.1,v.val.2),v.ticks+5⟩
  rate := a.rate+5
  out x h t := by
    cases x with
    | none => rfl
    | some y => exact a.out y h t
  back x h t := by
    cases x with
    | none => rfl
    | some y => simp only [Option.elim_some,Option.map_some,a.back y h]
  writeCost x h t := by
    cases x with
    | none => change 2 ≤ (a.rate+5)*(0+1); omega
    | some y =>
      change (a.put y t).ticks+5 ≤ (a.rate+5)*((a.code y).length+1)
      rw [Nat.add_mul]
      have := a.writeCost y h t
      omega
  readCost x h t := by
    cases x with
    | none => change 2 ≤ (a.rate+5)*(0+1); omega
    | some y =>
      change (a.get (a.tag y) (a.code y ++ t)).ticks+5 ≤ (a.rate+5)*((a.code y).length+1)
      rw [Nat.add_mul]
      have := a.readCost y h t
      omega

end Part

abbrev Descriptor := (Option Unit × Option (Unit × Unit)) × Option (Unit × Unit)
abbrev Pieces := (Option Word × Option (Word × Word)) × Option (Word × Word)

def pieces (x : Packet Word Word) : Pieces := ((x.recipient,x.boxes false),x.boxes true)

def packetOf (p : Pieces) : Packet Word Word :=
  ⟨p.1.1,fun r ↦ if r then p.2 else p.1.2⟩

theorem packetOf_pieces (x : Packet Word Word) : packetOf (pieces x) = x := by
  cases x
  dsimp only [packetOf,pieces]
  congr 1
  funext r
  cases r <;> rfl

def layout (x : Packet Word Word) : Descriptor :=
  ((x.recipient.map (fun _ ↦ ()),(x.boxes false).map (fun _ ↦ ((),()))),
    (x.boxes true).map (fun _ ↦ ((),())))

variable (f : Field k) (b : ℕ)

def bundle : Part Pieces Descriptor :=
  let pk := Part.single f
  let box := pk.pair (Part.single (fixedField b))
  (pk.optional.pair box.optional).pair box.optional

theorem bundle_code (x : Packet Word Word) :
    (bundle f b).code (pieces x) = writePacket k (fixed id b) x := rfl

theorem bundle_tag (x : Packet Word Word) : (bundle f b).tag (pieces x) = layout x := rfl

theorem bundle_rate : (bundle f b).rate = 199 := by
  change ((32+5)+(32+32+6+5)+6)+(32+32+6+5)+6 = 199
  decide

end BeeKEMVariants.Dynamic.D1Wire.Codec
