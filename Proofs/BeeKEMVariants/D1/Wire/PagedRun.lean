module

public import Proofs.BeeKEMVariants.D1.Wire.PagedWidth

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

open ScalarTransfer.KeyLaw UniformEntry Birth
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {mem : PublicRAM} {is : List ℕ} {e : ℕ → Fin Q} {key : Code Word}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Frontier.Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}

structure Result (Q : ℕ) where
  out : Entry Q
  state : PublicRAM
  ticks : ℕ

def submit (C : Local) (z n b : ℕ) (mem : PublicRAM) (live : Bool)
    (room : mem.heads < Q) (src : Feed Q) (u : ℕ → Bool) (x : Fin M)
    (f : Codec.Field key) (h : Meta.Record (Fin M)) (group auth : Word) : Result Q :=
  let out := serve C z n b (bank M mem) live ⟨mem.heads,room⟩ src u x f h group auth
  let save := RAM.attach M mem out.sent.exec.result.val.patch
  ⟨out,save.val,out.ticks+32*out.sent.exec.reads+save.ticks+8⟩

def Result.paid (v : Result Q) (extra : ℕ) :=
  v.ticks + extra*(v.out.sent.exec.reads+v.out.sent.exec.result.val.patch.length)

theorem size_bound
    (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) {group auth : Word} {out : Entry Q}
    (ok : Served p x d k w clock u (Play.actual z x c X k (Play.threshold Q M false) I)
      X q a e key group auth out) :
    out.sent.exec.result.val.patch.length + 1 ≤ out.sent.bytes.length ∧
      out.sent.exec.reads ≤ 2*out.sent.bytes.length := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  let message := Meta.message tr W q a key group auth
  have cnt := Codec.count_le_data p tr (X := X) rfl rfl pub valid pos group auth
  rw [Codec.transmitted_count p tr rfl rfl pub] at cnt
  have len : message.data.length+2 ≤ (Meta.encode x message).length := by
    rw [Meta.length_exact,Meta.contextBits,Meta.width]
    omega
  have bytes := (congrArg Work.value ok.frame.work).trans (Meta.submit_eq p tr rfl rfl pub key group auth)
  rw [← show _ = Meta.encode x message from bytes] at len
  have reads := ok.frame.cache
  have count := ok.frame.packets
  dsimp only [Sent.work,message,tr] at cnt len
  omega

theorem charged {v : Result Q} {h : ℕ}
    (time : v.out.ticks ≤ 4*v.out.sent.exec.stop + 5700*v.out.sent.bytes.length + 64*h)
    (size : v.out.sent.exec.result.val.patch.length + 1 ≤ v.out.sent.bytes.length ∧
      v.out.sent.exec.reads ≤ 2*v.out.sent.bytes.length)
    (total : v.ticks = v.out.ticks + 32*v.out.sent.exec.reads +
      (80*v.out.sent.exec.result.val.patch.length + 84) + 8)
    (extra : ℕ) :
    v.paid extra ≤ 4*v.out.sent.exec.stop + (5900+3*extra)*v.out.sent.bytes.length+64*h := by
  have n := Nat.mul_le_mul_left extra (show v.out.sent.exec.reads +
      v.out.sent.exec.result.val.patch.length ≤ 3*v.out.sent.bytes.length by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm extra 3,Nat.mul_assoc] at n
  rw [Result.paid,Nat.add_mul,Nat.mul_assoc 3 extra]
  omega

theorem saved {s : Storage} {ps : Patch Word Word}
    (old : Layout s mem) (ok : Supported M ps) :
    let r := (RAM.attach M mem ps).val
    Layout (append M s ps).val r ∧ r.heads = mem.heads+1 ∧
      r.used = mem.used+(2*ps.length+3) ∧
      (∀ o, (r.read M mem.heads o).val = ps.lookup o) ∧
      (∀ i < mem.heads, ∀ o, (r.read M i o).val = (mem.read M i o).val) := by
  have next := old.extend M ps
  refine ⟨next,(RAM.attach_cost ..).1,(RAM.attach_cost ..).2.1,?_,?_⟩
  · intro o
    rw [next.read,old.heads,hit s ok]
  intro i hi o
  rw [next.read,old.read,stable _ _ _ (hi.trans_eq old.heads)]

end BeeKEMVariants.Dynamic.D1Wire.Paged
