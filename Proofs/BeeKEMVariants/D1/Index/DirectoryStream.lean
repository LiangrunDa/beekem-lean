module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryRaw

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Wire

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire.Meta

variable {M : Nat} {Sig : Type} (x : Fin M)

def referenceStream (x : Fin M) (rs : List (Ref (Fin M))) :=
  (rs.flatMap (reference x).put).flatMap binary.put

structure Routed (M : Nat) (Sig : Type) where
  links : Archive.Links M Sig
  rest : Word
  extra : Nat

def bindMany (s : Archive M Sig) (i : Nat) (u : Word) : Nat → Routed M Sig
  | 0 => ⟨⟨s,[],1⟩,u,0⟩
  | n + 1 =>
    let r := referenceAt s.book i u
    let more := bindMany (s.blank r.ticket) i r.rest n
    ⟨⟨more.links.state,r.ticket.slot :: more.links.slots,
      r.ticket.frames + more.links.frames + 2⟩,more.rest,r.frames+more.extra⟩

theorem bind_eq (s : Archive M Sig) (i : Nat) (rs : List (Ref (Fin M))) (tail : Word) :
    let a := bindMany s i (referenceStream x rs ++ tail) rs.length
    a.links = s.tie i rs ∧ a.rest = tail ∧
      a.extra ≤ 3*(rs.map refBits).sum + 3*rs.length := by
  induction rs generalizing s with
  | nil => exact ⟨rfl,rfl,le_rfl⟩
  | cons r rs ih =>
    have eq : referenceStream x (r::rs) ++ tail =
        referenceBits x r ++ (referenceStream x rs ++ tail) := by
      rw [referenceStream,List.flatMap_cons,List.flatMap_append,List.append_assoc]
      rfl
    obtain ⟨ticket,left,charge⟩ := referenceAt_eq x s.book i r (referenceStream x rs ++ tail)
    obtain ⟨links,rest,cost⟩ := ih (s.blank (s.book.follow i r))
    simp only [eq,List.length_cons,bindMany,ticket,left,links,rest,Archive.tie,
      List.map_cons,List.sum_cons]
    exact ⟨trivial,trivial,by omega⟩

def headerBits (x : Fin M) (p : Document M Sig) :=
  nameBits x (pointerName p.id) ++ binary.put (Directory.fields p).length ++
    referenceStream x (Directory.fields p)

theorem from_header (v : Frame (Fin M)) :
    headerBits x (cachePacket v) = ((heads x).put v.info.header).flatMap binary.put := by
  have name : pointerName (cachePacket v).id = v.info.header.name := by
    simp only [cachePacket]
    cases v.info.kind <;> rfl
  have refs : Directory.fields (cachePacket v) = v.info.header.refs := by
    simp only [cachePacket]
    cases v.info.kind <;> rfl
  rw [headerBits,name,refs]
  change _ = ((address x).put v.info.header.name ++ v.info.header.refs.length ::
    v.info.header.refs.flatMap (reference x).put).flatMap binary.put
  rw [List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rfl

structure Prepared (M : Nat) (Sig : Type) where
  out : Archive.Prepared M Sig
  rest : Word
  extra : Nat

def rawPrepare (s : Archive M Sig) (aux : Bool) (n : Nat) (u : Word) : Prepared M Sig :=
  let head := addressAt aux u
  let who := s.book.reserve head.user head.serial
  let quantity := cut head.rest
  let links := bindMany (s.blank who) who.slot.who quantity.rest n
  ⟨⟨links.links.state,who.slot,links.links.slots,who.frames+links.links.frames+2⟩,
    links.rest,head.frames+quantity.used+links.extra⟩

theorem rawPrepare_eq (s : Archive M Sig) (p : Document M Sig) (tail : Word) :
    let raw := rawPrepare s (auxiliary p.id) (Directory.fields p).length (headerBits x p ++ tail)
    raw.out = s.prepare p ∧ raw.rest = tail ∧
      raw.extra ≤ 3*wireBits p + width p.refs.length + 3*p.refs.length := by
  let rs := Directory.fields p
  let body := binary.put rs.length ++ (referenceStream x rs ++ tail)
  obtain ⟨_,same,left,ticks⟩ := direct x p.id body s.book
  obtain ⟨links,rest,cost⟩ := bind_eq x (s.blank (s.book.openName p.id))
    (s.book.openName p.id).slot.who rs tail
  have eq : headerBits x p ++ tail = nameBits x (pointerName p.id) ++ body := by
    rw [headerBits,List.append_assoc,List.append_assoc]
  have n : p.refs.length = rs.length := (field_count _).symm
  change let raw := rawPrepare s (auxiliary p.id) rs.length (headerBits x p ++ tail)
         raw.out = _ ∧ raw.rest = _ ∧ raw.extra ≤ _
  rw [eq]
  dsimp only [rawPrepare]
  rw [same,left,ticks]
  dsimp only [body]
  rw [cut_field]
  dsimp only
  rw [links,rest]
  refine ⟨rfl,rfl,?_⟩
  rw [n]
  change _ ≤ 3*(weight p.id + (rs.map refBits).sum) + width rs.length + 3*rs.length
  omega

end BeeKEMVariants.Dynamic.Directory.Wire
