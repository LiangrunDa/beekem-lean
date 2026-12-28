module

public import Proofs.BeeKEMVariants.D1.Wire.CodecCheck

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Variants.C1 Stage

variable {M b total : ℕ} {k : Code Word} {f : Field k}
    {v : Meta.Frame (Fin M)} {xs : Patch Word Word} {w : Word}

structure Service (f : Field k) (b : ℕ) (v : Meta.Frame (Fin M))
    (xs : Patch Word Word) (w : Word) (total : ℕ) : Prop where
  signing : ∀ x : Fin M,
    let s := prepare x f b (fill v.info 0) v.group xs
    s.val = ({v with auth := []},Meta.signed x v) ∧ s.ticks ≤ total
  output : ∀ (x : Fin M) (rest : Word),
    let s := pack x f b (fill v.info 0) v.group xs v.auth rest
    s.val = (Meta.signed x v,w ++ rest) ∧ s.ticks ≤ total
  input : ∀ (x : Fin M) (rest : Word),
    let r := unpack x f b (w ++ rest)
    r.val = (v,Meta.signed x v,xs,rest) ∧ r.ticks ≤ total
  authenticated : ∀ (x : Fin M) (authentic : Meta.Auth M),
    authentic v.info.header.name.1 (Meta.signed x v) v.auth = true →
    let r := receive x f b authentic v.group w
    r.val = Meta.unpack x authentic v.group k b w ∧
    r.val = some (v.info,Meta.cachePacket v,xs) ∧ r.checks = 1 ∧ r.ticks ≤ total

theorem service (ok : Ready f b v xs) (keys : Meta.keyPackets k b v = (xs,[]))
    (anchor : Fin M) (wire : w = Meta.encode anchor v)
    (enough : 4000*(w.length+xs.length+1) ≤ total) : Service f b v xs w total := by
  have eq (x : Fin M) : w = Meta.encode x v := wire.trans (Meta.anchor_irrelevant _ _ v).1
  constructor
  · intro x
    obtain ⟨h,c⟩ := prepare_spec x ok
    have sub : (Meta.signed x v).length ≤ w.length := by
      rw [eq x,Meta.encode_eq,List.length_append,List.length_append]
      omega
    exact ⟨h,by omega⟩
  · intro x rest
    obtain ⟨h,c⟩ := pack_spec x ok rest
    rw [← eq x] at h c
    exact ⟨h,by omega⟩
  · intro x rest
    obtain ⟨h,c⟩ := unpack_spec x ok rest
    rw [← eq x] at h c
    exact ⟨h,by omega⟩
  · intro x authentic valid
    obtain ⟨h,one,c⟩ := receive_spec x ok authentic valid
    have same := receive_eq x ok keys authentic valid
    rw [← eq x] at h one c same
    exact ⟨same,h,one,c.trans enough⟩

theorem linear (ok : Ready f b v xs) (keys : Meta.keyPackets k b v = (xs,[]))
    (anchor : Fin M) (wire : w = Meta.encode anchor v)
    (thin : xs.length ≤ v.data.length+1) : Service f b v xs w (8000*w.length) := by
  apply service ok keys anchor wire
  rw [wire,Meta.length_exact,Meta.contextBits,Meta.width]
  omega

theorem attachment (f : Field k) (b : ℕ) (anchor : Fin M) (s : Ledger.State (Fin M))
    (note : Head.Note (Fin M) Unit) (group auth : Word) :
    let v := Meta.attach s note group auth
    let u := Meta.encode anchor v
    Service f b v [] u (8000*u.length) :=
  linear (attach_ready f s note group auth) rfl anchor rfl (Nat.zero_le _)

end BeeKEMVariants.Dynamic.D1Wire.Codec
