module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryStream

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Wire

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire.Meta

variable {M : Nat} {Sig : Type} (x : Fin M)

structure Search (M : Nat) (Sig : Type) where
  answer : Option (Handle × Directory.Record M Sig) × Nat
  extra : Nat

def rawFetch (s : Archive M Sig) (aux : Bool) (u : Word) : Search M Sig :=
  let tmp := addressAt aux u
  let a := s.book.query tmp.user tmp.serial
  ⟨(a.1.bind (fun k ↦ (s.cell k).map (Prod.mk k)),a.2+2), tmp.frames⟩

theorem rawFetch_eq (s : Archive M Sig) (p : Document M Sig) (tail : Word) :
    rawFetch s (auxiliary p.id) (headerBits x p ++ tail) = ⟨s.fetch p.id,3*weight p.id⟩ := by
  let rest := binary.put (Directory.fields p).length ++
    (referenceStream x (Directory.fields p) ++ tail)
  have eq : headerBits x p ++ tail = nameBits x (pointerName p.id) ++ rest := by
    rw [headerBits,List.append_assoc,List.append_assoc]
  obtain ⟨hit,_,_,cost⟩ := direct x p.id rest s.book
  rw [eq,rawFetch]
  dsimp only
  rw [hit,cost]
  rfl

structure Receipt (M : Nat) (Sig : Type) where
  result : Archive.Intake M Sig
  extra : Nat

def rawRegister (s : Archive M Sig) (p : Document M Sig) (n : Nat) (u : Word) : Receipt M Sig :=
  let old := rawFetch s (auxiliary p.id) u
  match old.answer.1 with
  | some (k,a) => ⟨⟨s,k,a,false,old.answer.2+1⟩,old.extra⟩
  | none =>
    let done := rawPrepare s (auxiliary p.id) n u
    let z := done.out
    let a := Directory.Record.mk p z.links false
    ⟨⟨z.state.write z.slot a,z.slot,a,true,old.answer.2+z.frames+2⟩,old.extra+done.extra⟩

theorem rawRegister_eq (s : Archive M Sig) (p : Document M Sig) (tail : Word) :
    let out := rawRegister s p (Directory.fields p).length (headerBits x p ++ tail)
    out.result = s.register p ∧ out.extra ≤ 6*wireBits p + width p.refs.length := by
  obtain ⟨same,_,cost⟩ := rawPrepare_eq x s p tail
  have count := Archive.ref_length_le (Directory.fields p)
  rw [field_count] at count
  simp only [rawRegister,rawFetch_eq x s p tail,same,Archive.register]
  cases hit : (s.fetch p.id).1 with
  | none =>
    simp only [true_and]
    unfold wireBits at cost ⊢
    omega
  | some pair =>
    obtain ⟨k,a⟩ := pair
    refine ⟨rfl,?_⟩
    dsimp only [wireBits]
    omega

theorem count_bits (v : Frame (Fin M)) : width (cachePacket v).refs.length ≤ metadataBits x v.info := by
  have n : (cachePacket v).refs.length = v.info.header.refs.length := by
    rw [← field_count]
    simp only [cachePacket]
    cases v.info.kind <;> rfl
  rw [n]
  apply le_trans _ (meta_mass x v)
  cases v.info with
  | mk h k =>
    have short : width h.refs.length ≤ mass ((heads x).put h) := by
      change _ ≤ mass (h.name.1.val :: h.name.2 :: h.refs.length :: _)
      rw [mass_cons,mass_cons,mass_cons]
      omega
    cases k with
    | inl =>
      change width h.refs.length ≤ mass ((heads x).put h ++ [0])
      rw [mass_append]
      exact short.trans (Nat.le_add_right _ _)
    | inr d =>
      change width h.refs.length ≤ mass ((heads x).put h ++ 1 :: (details x).put d)
      rw [mass_append]
      exact short.trans (Nat.le_add_right _ _)

theorem input_bound {s : Archive M Unit} (ok : s.Valid) (v : Frame (Fin M)) (tail : Word) :
    let encoded := ((heads x).put v.info.header).flatMap binary.put
    let raw := rawRegister s (cachePacket v) v.info.header.refs.length (encoded ++ tail)
    raw.result = s.register (cachePacket v) ∧
      raw.result.frames + raw.extra ≤ 57*metadataBits x v.info := by
  have size : (Directory.fields (cachePacket v)).length = v.info.header.refs.length := by
    simp only [cachePacket]
    cases v.info.kind <;> rfl
  obtain ⟨eq,cost⟩ := rawRegister_eq x s (cachePacket v) tail
  rw [from_header,size] at eq cost
  have main := register_bound x s ok v
  have sum := metadata x v
  have count := count_bits x v
  refine ⟨eq,?_⟩
  rw [eq]
  omega

end BeeKEMVariants.Dynamic.Directory.Wire
