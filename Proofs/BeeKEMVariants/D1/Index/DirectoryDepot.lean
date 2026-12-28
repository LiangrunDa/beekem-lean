module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryDevice
public import Proofs.BeeKEMVariants.D1.Index.DirectoryRegister

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

open Proofs.BeeKEM.Variants.C1.Head.LocalName

structure Depot (M : Nat) (Sig : Type) where
  dirs : Device
  cell : Handle → Option (Record M Sig)

namespace Depot

variable {M i : Nat} {Sig : Type} {s : Archive M Sig} {h : Depot M Sig}
    {x : Fin M} {p : Id M} {o : Book.Result} {a : Device.Issued Handle}

structure Layout (s : Archive M Sig) (h : Depot M Sig) : Prop where
  table : Device.Layout s.book h.dirs
  cell : ∀ k, s.book.live k → h.cell k = s.cell k

def empty (m : Memory) (f : Nat → Heap) (c : Handle → Option (Record M Sig)) : Depot M Sig :=
  ⟨.empty m f,c⟩

theorem initial (m : Memory) (f : Nat → Heap) (c : Handle → Option (Record M Sig)) :
    Layout (Archive.empty M Sig) (empty m f c) :=
  ⟨Device.initial ..,fun _ live ↦ False.elim (Nat.not_lt_zero _ live.1)⟩

def fetch (h : Depot M Sig) (p : Id M) : Option (Handle × Record M Sig) × Nat :=
  let a := h.dirs.query (person (signer p)) (label p)
  (a.1.bind fun k ↦ (h.cell k).map (Prod.mk k),a.2+2)

theorem fetch_eq (ok : Layout s h) (v : s.Valid) (p : Id M) : h.fetch p = s.fetch p := by
  simp only [fetch,Archive.fetch,Book.search,Device.query_eq ok.table v.book]
  cases found : (s.book.query (person (signer p)) (label p)).1 with
  | none => rfl
  | some k =>
    have hit := (v.book.query_spec (person (signer p)) (label p)).1.symm.trans found
    simp only [Option.bind_some,ok.cell k (v.book.hit hit)]

def blank (h : Depot M Sig) (a : Device.Issued Handle) : Depot M Sig :=
  ⟨a.state, if a.fresh then Function.update h.cell a.slot none else h.cell⟩

theorem blank_eq (ok : Layout s h) (add : Book.Bound s.book p o)
    (done : Device.Reserved a o) : Layout (s.blank o) (h.blank a) := by
  refine ⟨done.layout,?_⟩
  intro k live
  have old (ne : o.fresh = true → k ≠ o.slot) : s.book.live k := by
    rcases add.only k live with prev | same
    · exact prev
    by_contra bad
    rw [same] at bad
    exact ne (add.fresh.mpr bad) same
  simp only [blank,Archive.blank,done.fresh,done.slot]
  split
  · by_cases same : k = o.slot
    · simp only [same,Function.update_self]
    simp only [Function.update_of_ne same,ok.cell _ (old (fun _ ↦ same))]
  rename_i stale
  exact ok.cell k (old (fun e ↦ False.elim (stale e)))

def follow (h : Depot M Sig) (i : Nat) : Ref (Fin M) → Device.Issued Handle
  | .inl a => h.dirs.reserve (person a.1) (label (.inl a))
  | .inr n => h.dirs.reserveAt i (true :: D1Wire.Meta.binary.put n).toArray

theorem follow_eq (ok : Layout s h) (v : s.Valid)
    (atId : s.book.people.lookup (person x) = some i) (r : Ref (Fin M)) :
    Device.Reserved (h.follow i r) (s.book.follow i r) := by
  cases r with
  | inl a => exact Device.reserve_eq ok.table v.book _ _
  | inr n => exact (Device.reserveAt_eq ok.table v.book (v.book.people.bound atId) _).1

structure Links (M : Nat) (Sig : Type) where
  state : Depot M Sig
  slots : List Handle
  frames : Nat
  lines : Nat

def tie (h : Depot M Sig) (i : Nat) : List (Ref (Fin M)) → Links M Sig
  | [] => ⟨h,[],1,0⟩
  | r :: rs =>
    let a := h.follow i r
    let tail := tie (h.blank a) i rs
    ⟨tail.state,a.slot :: tail.slots,a.frames+tail.frames+2,a.lines+tail.lines⟩

theorem tie_eq (ok : Layout s h) (v : s.Valid)
    (atId : s.book.people.lookup (person x) = some i) (rs : List (Ref (Fin M))) :
    let out := h.tie i rs
    let ref := s.tie i rs
    Layout ref.state out.state ∧ out.slots = ref.slots ∧ out.frames = ref.frames ∧
      out.lines ≤ 4*rs.length := by
  induction rs generalizing s h with
  | nil => exact ⟨ok,rfl,rfl,le_rfl⟩
  | cons r rs ih =>
    have next := follow_eq ok v atId r
    have add := (Book.follow_spec v.book atId r).1
    have grow := Archive.blank_spec v add
    obtain ⟨layout,slots,steps,writes⟩ :=
      ih (blank_eq ok add next) grow.valid (grow.grows.person atId)
    simp only [tie,Archive.tie,List.length_cons,next.slot,next.frames,slots,steps]
    exact ⟨layout,trivial,trivial,(Nat.add_le_add next.lines writes).trans (by omega)⟩

structure Prepared (M : Nat) (Sig : Type) where
  state : Depot M Sig
  slot : Handle
  links : List Handle
  frames : Nat
  lines : Nat

def prepare (h : Depot M Sig) (p : Document M Sig) : Prepared M Sig :=
  let a := h.dirs.reserve (person (signer p.id)) (label p.id)
  let next := (h.blank a).tie a.slot.who (fields p)
  ⟨next.state,a.slot,next.slots,a.frames+next.frames+2,a.lines+next.lines⟩

theorem prepare_eq (ok : Layout s h) (v : s.Valid) (p : Document M Sig) :
    let out := h.prepare p
    let ref := s.prepare p
    Layout ref.state out.state ∧ out.slot = ref.slot ∧ out.links = ref.links ∧
      out.frames = ref.frames ∧ out.lines ≤ 4*(p.refs.length+1) := by
  let a := h.dirs.reserve (person (signer p.id)) (label p.id)
  let b := s.book.openName p.id
  have own : Device.Reserved a b := Device.reserve_eq ok.table v.book _ _
  have add := (Book.openName_spec v.book p.id).1
  have ext := Archive.blank_spec v add
  have owner := ((Book.locate_iff ..).mp add.hit).1
  obtain ⟨layout,links,steps,writes⟩ :=
    tie_eq (blank_eq ok add own) ext.valid (x := signer p.id) owner (fields p)
  rw [field_count] at writes
  change Layout (s.prepare p).state ((h.blank a).tie a.slot.who (fields p)).state ∧
    a.slot = b.slot ∧ ((h.blank a).tie a.slot.who (fields p)).slots = (s.prepare p).links ∧
    a.frames + ((h.blank a).tie a.slot.who (fields p)).frames + 2 = (s.prepare p).frames ∧
    a.lines + ((h.blank a).tie a.slot.who (fields p)).lines ≤ _
  rw [own.slot,own.frames]
  exact ⟨layout,rfl,links,by rw [steps]; rfl,(Nat.add_le_add own.lines writes).trans (by omega)⟩

end Depot
end BeeKEMVariants.Dynamic.Directory
