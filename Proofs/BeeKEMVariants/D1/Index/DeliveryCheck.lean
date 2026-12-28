module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryUnique

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Wire

variable {M b : ℕ} {k : Code Word} {f : Codec.Field k}

abbrev Fee (M : ℕ) := Fin M → Word → Word → ℕ

structure Original (M : ℕ) where
  frame : Meta.Frame (Fin M)
  patch : Patch Word Word
  raw : Word

def Original.content (a : Original M) : Codec.Delivery M :=
  (a.frame.info,Meta.cachePacket a.frame,a.patch)

def expected (x : Fin M) (k : Code Word) (b : ℕ) (v : Meta.Frame (Fin M)) : Original M :=
  ⟨v,(Meta.keyPackets k b v).1,Meta.encode x v⟩

structure Checked (M : ℕ) where
  file : Option (Original M)
  ticks : ℕ
  count : ℕ
  inside : ℕ

def Checked.project (c : Checked M) : Codec.Receipt M :=
  ⟨c.file.map Original.content,c.ticks,c.count⟩

def inspect (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M)
    (fee : Fee M) (group u : Word) : Checked M :=
  let r := Codec.screen x group u
  let v := r.val.1
  if r.val.2.2 then
    let inner := fee v.info.header.name.1 r.val.2.1 v.auth
    if auth v.info.header.name.1 r.val.2.1 v.auth then
      let p := Codec.plan v.info
      let data := Codec.getPackets f b p.val v.data
      let ans := if data.val.2.isEmpty then some (Original.mk v data.val.1 u) else none
      ⟨ans,r.ticks+p.ticks+data.ticks+28,1,inner⟩
    else ⟨none,r.ticks+12,1,inner⟩
  else ⟨none,r.ticks+4,0,0⟩

theorem inspect_eq (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M)
    (fee : Fee M) (group u : Word) :
    (inspect x f b auth fee group u).project = Codec.receive x f b auth group u := by
  simp only [inspect,Codec.receive]
  split
  · split
    · split <;> rfl
    rfl
  rfl

def internal (x : Fin M) (fee : Fee M) (v : Meta.Frame (Fin M)) :=
  fee v.info.header.name.1 (Meta.signed x v) v.auth

structure Certified (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M)
    (group : Word) (v : Meta.Frame (Fin M)) : Prop where
  fit : v.fits
  groupEq : v.group = group
  signed : auth v.info.header.name.1 (Meta.signed x v) v.auth = true
  service : Codec.Service f b v (Meta.keyPackets k b v).1 (Meta.encode x v)
    (8000*(Meta.encode x v).length)

variable {x : Fin M} {auth : Meta.Auth M} {group : Word} {v : Meta.Frame (Fin M)}

theorem Certified.accept (c : Certified x f b auth group v) :
    Meta.accept x auth group (Meta.encode x v) = some v :=
  (Meta.accept_iff ..).mpr ⟨⟨⟨c.fit,rfl⟩,c.signed⟩,c.groupEq⟩

theorem Certified.receive (c : Certified x f b auth group v) (fee : Fee M) :
    let u := Meta.encode x v
    let r := inspect x f b auth fee group u
    r.file = some (expected x k b v) ∧ r.project.val = Meta.unpack x auth group k b u ∧
      r.count = 1 ∧ r.inside = internal x fee v ∧ r.ticks ≤ 8000*u.length := by
  obtain ⟨same,content,calls,cost⟩ := c.service.authenticated x auth c.signed
  have screen := (Codec.screen_spec x v c.fit).1
  rw [c.groupEq] at same content calls cost screen
  have eq := inspect_eq x f b auth fee group (Meta.encode x v)
  rw [← eq] at same content calls cost
  refine ⟨?_,same,calls,?_,cost⟩
  · simp only [Checked.project,inspect,screen,c.signed,ite_true] at content ⊢
    split at content
    · rename_i good
      simp only [good,ite_true]
      simp only [Option.map_some,Option.some.injEq,Original.content,Prod.mk.injEq] at content
      rw [content.2.2]
      rfl
    contradiction
  simp only [inspect,screen,c.signed,ite_true,internal]

end BeeKEMVariants.Dynamic.Delivery
