module

public import Proofs.BeeKEMVariants.D1.Wire.EngineWire

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {bank : Bank Q} {j : Input Q} {key : Code Word}

structure Framed (x : Fin M) (n b pk a : ℕ) (live : Bool) (v : Meta.Frame (Fin M))
    (w : Work Word) (s : Sent) : Prop where
  signed : s.signed = Meta.signed x v
  work : s.work = w
  packets : s.exec.result.val.patch.length = a+2*live.toNat
  cost : s.exec.result.cost = calls a live
  tape : s.exec.stop = (3*a+2*live.toNat)*n + live.toNat*b
  cache : s.exec.reads ≤ 2*a+live.toNat
  process : s.ticks ≤ 4*s.exec.stop+3000*(s.bytes.length+a+2*live.toNat+1)
  linear : 0 < pk+b → s.ticks ≤ 4*s.exec.stop+5600*s.bytes.length

variable (f : Codec.Field key) (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

theorem framed (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (group auth : Word) (u : ℕ → Bool)
    (size : j.jobs.length = (tr.frame q).dirty.card)
    (same : (publish p.program z (S.pairs z).length (bits z) M bank a.row.isSome j u).result.val.patch =
      (transmit p tr X q a).value) :
    let s := send p.program z (S.pairs z).length (bits z) bank a.row.isSome j u
      tr.anchor f (Meta.record tr q a 0) group auth
    Framed tr.anchor (S.pairs z).length (bits z) key.width (tr.frame q).dirty.card
      a.row.isSome (Meta.message tr W q a key group auth)
      (Meta.submit p tr X q a key group auth) s := by
  let v := Meta.message tr W q a key group auth
  let machine := publish p.program z (S.pairs z).length (bits z) M bank a.row.isSome j u
  let s := encode tr.anchor f (bits z) (Codec.fill v.info 0) v.group v.auth machine
  have ready : Codec.Ready f (bits z) v machine.result.val.patch := by
    rw [show machine.result.val.patch = _ from same]
    exact Codec.message_ready f p tr ordinary honest pub valid group auth
  have count : machine.result.val.patch.length =
      (tr.frame q).dirty.card + 2*a.row.isSome.toNat := by
    rw [show machine.result.val.patch = _ from same,Codec.transmitted_count p tr ordinary honest pub]
  have cover : j.jobs.length ≤ machine.result.val.patch.length := by rw [count,size]; omega
  obtain ⟨stop,reads,alg,_⟩ := publish_cost p.program z (S.pairs z).length
    (bits z) M bank a.row.isSome j u key
  rw [size] at stop reads alg
  obtain ⟨signed,bytes,_⟩ := encode_spec (r := machine) tr.anchor ready
  have out : s.work = Meta.submit p tr X q a key group auth := by
    have wire : s.bytes = (Meta.submit p tr X q a key group auth).value :=
      bytes.trans (Meta.submit_eq p tr ordinary honest pub key group auth).symm
    have cost : s.exec.result.cost = (Meta.submit p tr X q a key group auth).cost :=
      alg.trans (transmit_cost p tr pub X).symm
    exact congrArg₂ Work.mk wire cost
  obtain ⟨general,positive⟩ := send_bound p.program z (S.pairs z).length (bits z)
    bank a.row.isSome j u tr.anchor ready cover
  refine ⟨signed,out,count,alg,stop,reads,?_,?_⟩
  · change s.ticks ≤ 4*s.exec.stop + 3000*(s.bytes.length+s.exec.result.val.patch.length+1)
      at general
    have le : s.exec.result.val.patch.length = _ := count
    rw [le,← Nat.add_assoc] at general
    exact general
  intro pos
  apply positive
  change machine.result.val.patch.length ≤ v.data.length+1
  rw [show machine.result.val.patch = _ from same]
  exact Codec.count_le_data p tr ordinary honest pub valid pos group auth

end BeeKEMVariants.Dynamic.D1Wire.Engine
