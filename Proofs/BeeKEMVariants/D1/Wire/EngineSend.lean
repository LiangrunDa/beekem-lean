module

public import Proofs.BeeKEMVariants.D1.Wire.EngineRows

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

variable (C : Local) (z M : ℕ)

def run (live : Bool) (g : Guide) (batch : D1Tape.Batch) : Run Output :=
  let table := allocate C z batch.rows
  if live then
    let personal := C.pair (z,batch.own)
    let root := given personal.1 g.root 1 table.val
    let top := makeCipher C z batch.last root.val.1 batch.word
    let rest := emit C z M personal.1 table.val g.rows root.val.2 [(0,memberPacket personal.1)]
    let packets := (M,sessionPacket top.val)::rest.val
    ⟨⟨packets,some personal,some batch.word⟩,
      (Counts.mk 1 0 0 1).plus (table.cost.plus (top.cost.plus rest.cost)),
      table.ticks+root.ticks+top.ticks+rest.ticks+32⟩
  else
    let rest := emit C z M [] table.val g.rows table.val []
    ⟨⟨rest.val,none,none⟩,table.cost.plus rest.cost,table.ticks+rest.ticks+12⟩

theorem run_calls (live : Bool) (g : Guide) (w : D1Tape.Batch) :
    (run C z M live g w).cost = calls w.rows.length live := by
  obtain ⟨ck,_,len⟩ := allocate_cost C z w.rows
  cases live <;>
    simp only [run,Bool.false_eq_true,ite_false,ite_true,emit_calls,ck,len] <;>
    simp only [Counts.plus,makeCipher,Counts.mk.injEq,calls,Bool.toNat_false,
      Bool.toNat_true,and_true] <;> omega

theorem run_cost (live : Bool) (g : Guide) (w : D1Tape.Batch) :
    let r := run C z M live g w
    r.ticks ≤ 125*w.rows.length+9*masks r.val.patch+70 := by
  let a := allocate C z w.rows
  have c : a.ticks = 14*w.rows.length+1 := (allocate_cost C z w.rows).2.1
  have l : a.val.length = w.rows.length := (allocate_cost C z w.rows).2.2
  cases live with
  | false =>
    have e := emit_cost C z M [] a.val g.rows a.val []
    dsimp only [a] at e c l
    simp only [run,Bool.false_eq_true,ite_false]
    omega
  | true =>
    let own := (C.pair (z,w.own)).1
    let hit := given own g.root 1 a.val
    have j := given_cost own g.root 1 a.val
    have t := seal_cost C z w.last hit.val.1 w.word
    have r := emit_cost C z M own a.val g.rows hit.val.2 [(0,memberPacket own)]
    dsimp only [own,hit,a] at j t r c l
    simp only [run,ite_true,masks,mask,sessionPacket,Bool.false_eq_true,ite_false,
      Option.elim_some,Option.elim_none]
    omega

theorem run_wire (live : Bool) (g : Guide) (w : D1Tape.Batch) (k : Code Word) (b : ℕ) :
    let r := run C z M live g w
    r.ticks ≤ 125*w.rows.length + 9*(write k (fixed id b) r.val.patch).length+70 := by
  have c := run_cost C z M live g w
  have sub := masks_le k b (run C z M live g w).val.patch
  dsimp only at c ⊢
  omega

end BeeKEMVariants.Dynamic.D1Wire.Engine
