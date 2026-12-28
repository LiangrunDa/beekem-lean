module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryPath
public import Proofs.BeeKEMVariants.D1.Wire.WireHeadReceive

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Wire

open Proofs.BeeKEM.Variants.C1.Head.LocalName
open Proofs.BeeKEM.Security.PPT (Word)
open D1Wire.Meta

variable {M : Nat} (x : Fin M)

def mass (xs : List Nat) := (xs.map width).sum

theorem mass_append (xs ys : List Nat) : mass (xs ++ ys) = mass xs + mass ys := by
  rw [mass,List.map_append,List.sum_append]
  rfl

theorem mass_cons (a : Nat) (xs : List Nat) : mass (a::xs) = width a + mass xs := by
  rw [mass,List.map_cons,List.sum_cons]
  rfl

theorem ref_bound (r : Ref (Fin M)) : refBits r ≤ mass ((reference x).put r) := by
  cases r with
  | inl a =>
    change width a.1.val + (1 + width a.2) ≤ mass [0,a.1.val,a.2]
    rw [mass_cons,mass_cons,mass_cons]
    have zero : width 0 = 1 := rfl
    omega
  | inr n =>
    change 1 + width n ≤ mass [1,n]
    rw [mass_cons,mass_cons]
    have one : 1 ≤ width 1 := Nat.succ_pos _
    omega

theorem refs_bound (rs : List (Ref (Fin M))) :
    (rs.map refBits).sum ≤ mass (rs.flatMap (reference x).put) := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,mass_append]
    exact Nat.add_le_add (ref_bound x r) ih

theorem id_bound (h : Header (Fin M)) :
    width h.name.1.val + (1 + width h.name.2) + (h.refs.map refBits).sum ≤
      mass ((heads x).put h) := by
  change _ ≤ mass (h.name.1.val :: h.name.2 :: h.refs.length ::
    h.refs.flatMap (reference x).put)
  rw [mass_cons,mass_cons,mass_cons]
  have := refs_bound x h.refs
  have positive : 1 ≤ width h.refs.length := Nat.succ_pos _
  omega

theorem meta_mass (v : Frame (Fin M)) :
    mass ((D1Wire.Meta.fields x).put v.info) ≤ metadataBits x v.info := by
  change _ ≤ mass (_ :: _)
  rw [mass_cons]
  exact Nat.le_add_left _ _

theorem packet_bound (v : Frame (Fin M)) :
    wireBits (cachePacket v) ≤ mass ((heads x).put v.info.header) := by
  have eq : wireBits (cachePacket v) = width v.info.header.name.1.val +
      (1 + width v.info.header.name.2) + (v.info.header.refs.map refBits).sum := by
    simp only [cachePacket]
    cases v.info.kind <;> rfl
  exact eq.trans_le (id_bound x _)

theorem metadata (v : Frame (Fin M)) : wireBits (cachePacket v) ≤ metadataBits x v.info := by
  apply (packet_bound x v).trans
  apply le_trans _ (meta_mass x v)
  cases r : v.info with
  | mk h k =>
    cases k with
    | inl _ =>
      change _ ≤ mass ((heads x).put h ++ [0])
      rw [mass_append]
      exact Nat.le_add_right _ _
    | inr d =>
      change _ ≤ mass ((heads x).put h ++ 1 :: (details x).put d)
      rw [mass_append]
      exact Nat.le_add_right _ _

theorem packet_bits (v : Frame (Fin M)) :
    wireBits (cachePacket v) ≤ (encode x v).length := by
  apply (metadata x v).trans
  rw [length_exact]
  omega

theorem metadata_fixed (v : Frame (Fin M)) {w : Nat}
    (cap : ∀ i ∈ values x v.info, i < 2^w) :
    metadataBits x v.info ≤ (values x v.info).length * (2*w+1) := by
  have h := List.sum_le_length_nsmul ((values x v.info).map width) (2*w+1) (by
    intro k hk
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hk
    exact width_fit (cap _ mem))
  simpa only [metadataBits,List.length_map,smul_eq_mul] using h

theorem register_bound (s : Archive M Unit) (ok : s.Valid) (v : Frame (Fin M)) :
    (s.register (cachePacket v)).frames ≤ 50*metadataBits x v.info :=
  (Archive.register_spec ok _).charge.trans (Nat.mul_le_mul_left _ (metadata x v))

theorem accepted (s : Archive M Unit) (ok : s.Valid) (auth : Auth M)
    {group u : Word} {v : Frame (Fin M)} (hit : accept x auth group u = some v) :
    let p := cachePacket v
    Archive.Registered s p (s.register p) ∧
      (s.register p).frames ≤ 50*u.length ∧ (s.register p).state.book.bits ≤ s.book.bits + u.length := by
  obtain ⟨⟨⟨_,eq⟩,_⟩,_⟩ := (accept_iff ..).mp hit
  have reg := Archive.register_spec ok (cachePacket v)
  have bits := packet_bits x v
  rw [eq] at bits
  exact ⟨reg,reg.charge.trans (Nat.mul_le_mul_left _ bits), by
    have bound := reg.bits
    split at bound <;> omega⟩

end BeeKEMVariants.Dynamic.Directory.Wire
