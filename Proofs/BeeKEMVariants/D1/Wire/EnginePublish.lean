module

public import Proofs.BeeKEMVariants.D1.Wire.EngineFrame

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

variable {Q M : ℕ} {bank : Bank Q} {live : Bool} {j : Input Q}

structure Execution where
  result : Run Output
  stop : ℕ
  reads : ℕ
  ticks : ℕ

variable (C : Local) (z n b : ℕ)

def publish (M : ℕ) (bank : Bank Q) (live : Bool) (j : Input Q) (u : ℕ → Bool) : Execution :=
  let p := route bank live j
  let w := D1Tape.split n b live p.ids u
  let r := run C z M live p.g w.value
  ⟨r,w.stop,p.reads,p.ticks+w.ticks+r.ticks+12⟩

theorem publish_cost (M : ℕ) (bank : Bank Q) (live : Bool) (j : Input Q)
    (u : ℕ → Bool) (k : Code Word) :
    let r := publish C z n b M bank live j u
    let a := j.jobs.length
    let bytes := write k (fixed id b) r.result.val.patch
    r.stop = (3*a+2*live.toNat)*n + live.toNat*b ∧
      r.reads ≤ 2*a+live.toNat ∧ r.result.cost = calls a live ∧
      r.ticks ≤ 4*r.stop + 171*a + 9*bytes.length + 114 := by
  let p := route bank live j
  let w := D1Tape.split n b live p.ids u
  obtain ⟨ids,_,_,reads,fee⟩ := route_spec bank live j
  have len : p.ids.length = j.jobs.length := by
    rw [show p.ids = _ from ids,List.length_reverse,List.length_map]
  obtain ⟨stop,read,rows⟩ := D1Tape.split_cost n b live p.ids u
  have size : w.value.rows.length = j.jobs.length := by
    rw [← List.length_map (f := D1Tape.Triple.id),show _ = _ from rows,len]
  have eq := run_calls C z M live p.g w.value
  have cost := run_wire C z M live p.g w.value k b
  rw [size] at eq cost
  rw [D1Tape.length,len] at stop
  rw [len] at read
  refine ⟨stop,reads,eq,?_⟩
  dsimp only [publish,p,w] at read cost ⊢
  omega

theorem publish_bits (M : ℕ) (bank : Bank Q) (live : Bool) (j : Input Q)
    (u : ℕ → Bool) :
    let p := route bank live j
    let w := D1Tape.split n b live p.ids u
    w.value.bits = (List.range (publish C z n b M bank live j u).stop).map u :=
  (D1Tape.payload ..).1

theorem publish_eq (v : Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (inside : v.dirty ⊆ Heap.parents v.n)
    (ok : Aligned bank live j v.dirty (outside v rank past old)) (u : ℕ → Bool) :
    let r := publish C z n b M bank live j u
    let t := D1Tape.coins v.dirty live n b u
    let w := Entropy.produce C z t v rank past old live
    r.result.val = raw w.value ∧ asWork b r.result = w := by
  dsimp only [publish]
  rw [ok.ids,D1Tape.split_sorted,ok.run]
  exact run_eq C z _ v rank past old live inside

theorem sample_eq (h : Variants.C1.History (Fin M)) (old : ℕ → Patch Word Word)
    (a : Variants.C1.Event (Fin M))
    (inside : Entropy.dirty h a ⊆ Heap.parents (Recover.layout (h.publish a) h.rank).n)
    (ok : Aligned bank a.row.isSome j (Entropy.dirty h a)
      (outside (Recover.layout (h.publish a) h.rank) h.rank (h.inbox a.author) old))
    (u : ℕ → Bool) :
    let r := publish C z n b M bank a.row.isSome j u
    let w := Entropy.sample C z h old a n b (fun i ↦ u i.val)
    r.result.val = raw w.value ∧ asWork b r.result = w :=
  publish_eq C z n b _ _ _ _ inside ok u

end BeeKEMVariants.Dynamic.D1Wire.Engine
