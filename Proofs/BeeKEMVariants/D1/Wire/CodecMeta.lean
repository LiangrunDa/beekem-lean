module

public import Proofs.BeeKEMVariants.D1.Wire.CodecBinary

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Variants.C1.Head
open LocalName
open Meta (Operation Main Edit)

variable {M : ℕ} (anchor : Fin M)

abbrev uint := Engine.atom (0 : ℕ)
abbrev unitCode := Engine.empty

def user : Engine (Fin M) ℕ :=
  uint.convert Fin.val (fun i ↦ if h : i < M then ⟨i,h⟩ else anchor)
    (by intro x; simp only [dite_eq_left x.isLt])

def address := (user anchor).pair uint
def reference := (address anchor).alt uint

def heads :=
  ((address anchor).pair ((reference anchor).many
    (by intro x; cases x <;> exact Nat.zero_lt_succ _) uint)).convert
      (fun h : LocalName.Header (Fin M) ↦ (h.name,h.refs)) (fun x ↦ ⟨x.1,x.2⟩) (by intro h; rfl)

def operations : Engine (Operation (Fin M)) ℕ :=
  (((uint.pair uint).alt unitCode).alt
    (((user anchor).pair (uint.pair (uint.pair uint))).alt (user anchor))).convert
      (fun op ↦ match op with
        | .join r t => .inl (.inl (r,t))
        | .update => .inl (.inr ())
        | .grant x j r s => .inr (.inl (x,j,r,s))
        | .remove x => .inr (.inr x))
      (fun e ↦ match e with
        | .inl (.inl (r,t)) => .join r t
        | .inl (.inr ()) => .update
        | .inr (.inl (x,j,r,s)) => .grant x j r s
        | .inr (.inr x) => .remove x)
      (by intro op; cases op <;> rfl)

def changes : Engine Stage.Change ℕ :=
  ((unitCode.alt unitCode).alt (uint.alt uint)).convert
    (fun c ↦ match c with
      | .keep => .inl (.inl ())
      | .grow => .inl (.inr ())
      | .replace v => .inr (.inl v)
      | .shrink v => .inr (.inr v))
    (fun e ↦ match e with
      | .inl (.inl ()) => .keep
      | .inl (.inr ()) => .grow
      | .inr (.inl v) => .replace v
      | .inr (.inr v) => .shrink v)
    (by intro c; cases c <;> rfl)

def edits : Engine (Edit (Fin M)) ℕ :=
  changes.alt ((address anchor).many (fun _ ↦ by change 0 < 2; decide) uint)

def details : Engine (Main (Fin M)) ℕ :=
  ((operations anchor).pair (uint.pair (uint.pair (uint.pair
      ((edits anchor).pair uint))))).convert
    (fun d ↦ (d.op,d.prior,d.structural,d.leaves,d.edit,d.payloadBits))
    (fun (op,b,c,n,e,k) ↦ ⟨op,b,c,n,e,k⟩) (by intro d; rfl)

def fields : Engine (Meta.Record (Fin M)) ℕ :=
  ((heads anchor).pair (unitCode.alt (details anchor))).convert
    (fun h ↦ (h.header,h.kind)) (fun p ↦ ⟨p.1,p.2⟩) (by intro h; rfl)

theorem fields_code (v : Meta.Record (Fin M)) :
    (fields anchor).code v = (Meta.fields anchor).put v := rfl

theorem fields_rate : (fields anchor).rate ≤ 1024 := by
  change (fields (0 : Fin 1)).rate ≤ 1024
  decide

end BeeKEMVariants.Dynamic.D1Wire.Codec
