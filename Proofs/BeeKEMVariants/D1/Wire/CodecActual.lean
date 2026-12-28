module

public import Proofs.BeeKEMVariants.D1.Wire.CodecEnvelope

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z b : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {k : Code Word} (f : Field k)

theorem good_content {α β : Type} (pk : α → Word) (box : β → Word)
    {c : Content α β} (valid : Valid (k.along pk) ((fixed id b).along box) c)
    (d : Finset ℕ) (live : Bool) :
    Good f b (represent pk box (c.patch M d live)) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  rw [Content.patch,List.mem_append,List.mem_append] at hp
  rcases hp with (top|row)|member
  · cases live with
    | false => contradiction
    | true =>
      obtain rfl := List.mem_singleton.mp top
      exact ⟨⟨trivial,valid.top⟩,trivial⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp row
    exact ⟨⟨valid.key i,valid.box i false⟩,valid.box i true⟩
  cases live with
  | false => contradiction
  | true =>
    obtain rfl := List.mem_singleton.mp member
    exact ⟨⟨valid.personal,trivial⟩,trivial⟩

theorem attach_ready (s : Ledger.State (Fin M)) (p : Head.Note (Fin M) Unit)
    (group auth : Word) : Ready f b (Meta.attach s p group auth) [] :=
  ⟨rfl,plans_aux _ rfl,fun _ h ↦ False.elim (List.not_mem_nil h),rfl⟩

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

theorem message_ready (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) (group auth : Word) :
    Ready f (bits z) (Meta.message tr W q a k group auth) (transmit p tr X q a).value := by
  rw [transmit_eq p tr ordinary honest pub]
  refine ⟨Meta.message_fits tr honest pub ok group auth,
    plans_record tr pub _ _ _,?_,?_⟩
  · rw [patch_eq tr pub]
    exact good_content f _ _ (valid_generated tr (k := k.along (W.pk z)) honest ok q) _ _
  · rw [write_represent]
    rfl

theorem transmitted_count (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a) :
    (transmit p tr X q a).value.length =
      (tr.frame q).dirty.card + 2*a.row.isSome.toNat := by
  rw [transmit_eq p tr ordinary honest pub,represent,List.length_map,patch_length tr pub,
    live_eq tr pub]

theorem count_le {w b : ℕ} (pos : 0 < w+b) (n : ℕ) (u : Bool) :
    n + 2*u.toNat ≤ payload w b n u + 1 := by
  have h : n ≤ n * (3*w + 2*b) := Nat.le_mul_of_pos_right _ (by omega)
  cases u <;> simp only [payload,Bool.toNat_true,Bool.toNat_false,one_mul,zero_mul] <;> omega

theorem count_le_data (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (group auth : Word) :
    (transmit p tr X q a).value.length ≤
      (Meta.message tr W q a k group auth).data.length+1 := by
  rw [transmitted_count p tr ordinary honest pub,Meta.message_size tr honest pub ok]
  exact count_le pos _ _

end BeeKEMVariants.Dynamic.D1Wire.Codec
