module

public import Proofs.BeeKEMVariants.D1.Wire.CodecService

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {k : Code Word} (f : Field k) (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

theorem skeleton (q : Fin Q) (a : Variants.C1.Event (Fin M)) (k : Code Word) :
    fill (Meta.info tr q a k) 0 = Meta.record tr q a 0 := rfl

theorem keys_submit (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (group auth : Word) :
    Meta.keyPackets k (bits z) (Meta.message tr W q a k group auth) =
      ((transmit p tr X q a).value,[]) := by
  rw [transmit_eq p tr ordinary honest pub,Meta.packet_fields tr honest pub raw ok]

theorem submit (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (group auth : Word) :
    let w := (Meta.submit p tr X q a k group auth).value
    Service f (bits z) (Meta.message tr W q a k group auth) (transmit p tr X q a).value w
      (4000*(w.length + (tr.frame q).dirty.card + 2*a.row.isSome.toNat + 1)) := by
  apply service (message_ready f p tr ordinary honest pub ok group auth)
    (keys_submit p tr ordinary honest pub raw ok group auth) tr.anchor
    (Meta.submit_eq p tr ordinary honest pub k group auth)
  rw [transmitted_count p tr ordinary honest pub,Nat.add_assoc _ _ (2*a.row.isSome.toNat)]

theorem submit_linear (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (group auth : Word) :
    let w := (Meta.submit p tr X q a k group auth).value
    Service f (bits z) (Meta.message tr W q a k group auth) (transmit p tr X q a).value w
      (8000*w.length) :=
  linear (message_ready f p tr ordinary honest pub ok group auth)
    (keys_submit p tr ordinary honest pub raw ok group auth) tr.anchor
    (Meta.submit_eq p tr ordinary honest pub k group auth)
    (count_le_data p tr ordinary honest pub ok pos group auth)

theorem fixed_width (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    {width : ℕ} (sz : ∀ v : Seed S z, (W.pk z (generate S z v).1).length = width)
    (group auth : Word) :
    let c := fixed id width
    let w := (Meta.submit p tr X q a c group auth).value
    Service (fixedField width) (bits z) (Meta.message tr W q a c group auth)
      (transmit p tr X q a).value w
      (4000*(w.length + (tr.frame q).dirty.card + 2*a.row.isSome.toNat + 1)) :=
  submit (fixedField width) p tr ordinary honest pub rfl sz group auth

theorem fixed_linear (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    {width : ℕ} (sz : ∀ v : Seed S z, (W.pk z (generate S z v).1).length = width)
    (pos : 0 < width + bits z) (group auth : Word) :
    let c := fixed id width
    let w := (Meta.submit p tr X q a c group auth).value
    Service (fixedField width) (bits z) (Meta.message tr W q a c group auth)
      (transmit p tr X q a).value w (8000*w.length) :=
  submit_linear (fixedField width) p tr ordinary honest pub rfl sz pos group auth

end BeeKEMVariants.Dynamic.D1Wire.Codec
