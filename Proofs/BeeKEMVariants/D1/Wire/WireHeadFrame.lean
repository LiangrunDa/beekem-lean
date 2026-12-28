module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadFields

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Variants.C1.Head

variable {M : ℕ} (anchor : Fin M)

def headerFormat := blob.pair ((fields anchor).through numbers)

def header (group : Word) (h : Record (Fin M)) : Word :=
  true :: (headerFormat anchor).put (group,h)

def preamble (group : Word) (h : Record (Fin M)) (auth : Word) : Word :=
  binary.put auth.length ++ header anchor group h

structure Frame (U : Type) where
  group : Word
  info : Record U
  data : Word
  auth : Word

def Frame.fits (v : Frame (Fin M)) := v.data.length = v.info.payload

def signed (v : Frame (Fin M)) := header anchor v.group v.info ++ v.data

def encode (v : Frame (Fin M)) := preamble anchor v.group v.info v.auth ++ v.data ++ v.auth

theorem encode_eq (v : Frame (Fin M)) :
    encode anchor v = binary.put v.auth.length ++ signed anchor v ++ v.auth := by
  simp only [encode,preamble,signed,List.append_assoc]

def readHeader (u : Word) : (ℕ × Word × Record (Fin M)) × Word :=
  let a := binary.get u
  let b := (headerFormat anchor).get a.2.tail
  ((a.1,b.1),b.2)

theorem header_parse (group : Word) (h : Record (Fin M)) (auth rest : Word) :
    readHeader anchor (preamble anchor group h auth ++ rest) =
      ((auth.length,group,h),rest) := by
  simp only [readHeader,preamble,header,List.append_assoc,binary.undo,List.cons_append,
    List.tail_cons,Format.undo]

def parse (u : Word) : Frame (Fin M) × Word :=
  let h := readHeader anchor u
  let n := h.1.2.2.payload
  let t := h.2.drop n
  (⟨h.1.2.1,h.1.2.2,h.2.take n,t.take h.1.1⟩,t.drop h.1.1)

theorem parse_encode (v : Frame (Fin M)) (ok : v.fits) (rest : Word) :
    parse anchor (encode anchor v ++ rest) = (v,rest) := by
  have h : v.info.payload = v.data.length := ok.symm
  simp only [parse,encode,List.append_assoc,header_parse,h,List.take_left,List.drop_left]

def checked (u : Word) : Option (Frame (Fin M)) :=
  let v := (parse anchor u).1
  if v.data.length = v.info.payload ∧ encode anchor v = u then some v else none

theorem checked_iff (u : Word) (v : Frame (Fin M)) :
    checked anchor u = some v ↔ v.fits ∧ encode anchor v = u := by
  constructor
  · dsimp only [checked]
    split
    · rename_i good
      intro h
      rw [← Option.some.inj h]
      exact good
    intro h
    contradiction
  rintro ⟨ok,rfl⟩
  have h := parse_encode anchor v ok []
  rw [List.append_nil] at h
  simp only [checked,h,and_true]
  exact ite_eq_left ok

def verify (authentic : Fin M → Word → Word → Bool) (u : Word) :=
  (checked anchor u).filter fun v ↦ authentic v.info.header.name.1 (signed anchor v) v.auth

theorem verify_iff (authentic : Fin M → Word → Word → Bool) (u : Word) (v : Frame (Fin M)) :
    verify anchor authentic u = some v ↔
      (v.fits ∧ encode anchor v = u) ∧
        authentic v.info.header.name.1 (signed anchor v) v.auth = true := by
  rw [verify,Option.filter_eq_some_iff,checked_iff]

def contextBits (group auth : Word) :=
  1 + width group.length + group.length + width auth.length + auth.length

def values (h : Record (Fin M)) :=
  let xs := (fields anchor).put h
  xs.length :: xs

def indexBits (h : Record (Fin M)) := widest (values anchor h)

def metadataBits (h : Record (Fin M)) := ((values anchor h).map width).sum

theorem length_exact (v : Frame (Fin M)) :
    (encode anchor v).length = contextBits v.group v.auth +
      metadataBits anchor v.info + v.data.length := by
  have len : (header anchor v.group v.info).length =
      (blob.put v.group ++ numbers.put ((fields anchor).put v.info)).length + 1 := rfl
  simp only [encode,preamble,len,List.length_append,blob_length,
    binary_length,numbers_length,contextBits,metadataBits,values]
  omega

theorem meta_bound (h : Record (Fin M)) :
    metadataBits anchor h ≤ (((fields anchor).put h).length + 1) * indexBits anchor h := by
  simpa only [numbers_length,metadataBits,indexBits,values] using numbers_bound ((fields anchor).put h)

theorem publication_bound (h : LocalName.Header (Fin M)) (d : Main (Fin M)) :
    metadataBits anchor ⟨h,.inr d⟩ ≤
      (19 + 3*h.refs.length + 2*slotCount d.edit) * indexBits anchor ⟨h,.inr d⟩ := by
  apply (meta_bound anchor _).trans
  exact Nat.mul_le_mul_right _ (by have := real_fields_bound anchor h d; omega)

theorem attachment_bound (h : LocalName.Header (Fin M)) :
    metadataBits anchor ⟨h,.inl ()⟩ ≤
      (5 + 3*h.refs.length) * indexBits anchor ⟨h,.inl ()⟩ := by
  apply (meta_bound anchor _).trans
  exact Nat.mul_le_mul_right _ (by have := note_fields_bound anchor h; omega)

end BeeKEMVariants.Dynamic.D1Wire.Meta
