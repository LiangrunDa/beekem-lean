module

public import Proofs.BeeKEMVariants.D1.Wire.EngineIssue
public import Proofs.BeeKEMVariants.D1.Stream.Dispatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

variable {Q M b : ℕ} {key : Code Word} {f : Codec.Field key}

structure Sent where
  exec : Execution
  signed : Word
  bytes : Word
  ticks : ℕ

def Sent.work (s : Sent) : Work Word := ⟨s.bytes,s.exec.result.cost⟩

def encode (x : Fin M) (f : Codec.Field key) (b : ℕ)
    (h : Meta.Record (Fin M)) (group auth : Word) (r : Execution) : Sent :=
  let v := Codec.pack x f b h group r.result.val.patch auth []
  ⟨r,v.val.1,v.val.2,r.ticks+v.ticks+8⟩

def send (C : Local) (z n b : ℕ) (bank : Bank Q) (live : Bool) (p : Input Q)
    (u : ℕ → Bool) (x : Fin M) (f : Codec.Field key) (h : Meta.Record (Fin M))
    (group auth : Word) : Sent :=
  let r := publish C z n b M bank live p u
  encode x f b h group auth r

theorem encode_spec (x : Fin M) {v : Meta.Frame (Fin M)} {r : Execution}
    (ok : Codec.Ready f b v r.result.val.patch) :
    let s := encode x f b (Codec.fill v.info 0) v.group v.auth r
    s.signed = Meta.signed x v ∧ s.bytes = Meta.encode x v ∧
      s.ticks ≤ r.ticks + 2700*(s.bytes.length + r.result.val.patch.length + 1) + 8 := by
  obtain ⟨h,c⟩ := Codec.pack_spec x ok []
  rw [List.append_nil] at h
  simp only [encode,h,true_and]
  omega

theorem send_bound (C : Local) (z n b : ℕ) (bank : Bank Q) (live : Bool)
    (p : Input Q) (u : ℕ → Bool) (x : Fin M) {v : Meta.Frame (Fin M)}
    (ok : Codec.Ready f b v (publish C z n b M bank live p u).result.val.patch)
    (cover : p.jobs.length ≤ (publish C z n b M bank live p u).result.val.patch.length) :
    let s := send C z n b bank live p u x f (Codec.fill v.info 0) v.group v.auth
    let L := s.bytes.length
    let P := s.exec.result.val.patch.length
    s.ticks ≤ 4*s.exec.stop + 3000*(L+P+1) ∧
      (P ≤ v.data.length+1 → s.ticks ≤ 4*s.exec.stop + 5600*L) := by
  obtain ⟨_,_,_,c⟩ := publish_cost C z n b M bank live p u key
  rw [← ok.bytes] at c
  obtain ⟨_,eq,fee⟩ := encode_spec (r := publish C z n b M bank live p u) x ok
  have min : v.data.length+2 ≤ (Meta.encode x v).length := by
    rw [Meta.length_exact,Meta.contextBits,Meta.width]
    omega
  rw [eq] at fee
  dsimp only [send]
  rw [eq]
  change _ ≤ 4*(publish C z n b M bank live p u).stop +
      3000*((Meta.encode x v).length+(publish C z n b M bank live p u).result.val.patch.length+1) ∧
    ((publish C z n b M bank live p u).result.val.patch.length ≤ _ →
      _ ≤ 4*(publish C z n b M bank live p u).stop + _)
  omega

end BeeKEMVariants.Dynamic.D1Wire.Engine
