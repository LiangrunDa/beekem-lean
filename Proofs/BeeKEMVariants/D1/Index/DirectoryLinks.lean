module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryArchive

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Archive

open Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {M i : Nat} {Sig : Type} {s u : Archive M Sig} {x : Fin M} {p : Document M Sig}

structure Links (M : Nat) (Sig : Type) where
  state : Archive M Sig
  slots : List Handle
  frames : Nat

def tie (s : Archive M Sig) (i : Nat) : List (Ref (Fin M)) → Links M Sig
  | [] => ⟨s,[],1⟩
  | r :: rs =>
    let a := s.book.follow i r
    let tail := tie (s.blank a) i rs
    ⟨tail.state,a.slot :: tail.slots, a.frames + tail.frames + 2⟩

structure Tied (s : Archive M Sig) (x : Fin M) (rs : List (Ref (Fin M)))
    (out : Links M Sig) : Prop where
  expand : Expansion s out.state
  attached : Wired out.state.book (rs.map (ptr x)) out.slots
  users : out.state.book.people.used ≤ s.book.people.used + rs.length
  records : out.state.book.files ≤ s.book.files + rs.length
  bits : out.state.book.bits ≤ s.book.bits + (rs.map refBits).sum
  cost : out.frames ≤ 6*(rs.map refBits).sum + 23*rs.length + 1

theorem tie_spec (ok : Valid s) (found : s.book.people.lookup (person x) = some i)
    (rs : List (Ref (Fin M))) : Tied s x rs (s.tie i rs) := by
  induction rs generalizing s with
  | nil => exact ⟨.id ok, .nil,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | cons r rs ih =>
    let a := s.book.follow i r
    obtain ⟨add,people,bits,cost⟩ := Book.follow_spec ok.book found r
    have expand := blank_spec ok add
    have tail := ih expand.valid (expand.grows.person found)
    have hit : (s.blank a).book.resolve (ptr x r) = some a.slot := add.hit
    refine ⟨expand.trans tail.expand, .cons (tail.expand.grows.address hit) tail.attached,
      ?_,?_,?_,?_⟩
    · have later := tail.users
      dsimp only [tie,blank,List.length_cons] at later ⊢
      omega
    · have later := tail.records
      have now := add.number
      dsimp only [tie,blank,List.length_cons] at later ⊢
      split at now <;> omega
    · have later := tail.bits
      dsimp only [tie,blank] at later ⊢
      rw [List.map_cons,List.sum_cons]
      omega
    · have later := tail.cost
      dsimp only [tie,List.length_cons]
      rw [List.map_cons,List.sum_cons]
      omega

structure Prepared (M : Nat) (Sig : Type) where
  state : Archive M Sig
  slot : Handle
  links : List Handle
  frames : Nat

def prepare (s : Archive M Sig) (p : Document M Sig) : Prepared M Sig :=
  let self := s.book.openName p.id
  let refs := tie (s.blank self) self.slot.who (fields p)
  ⟨refs.state,self.slot,refs.slots,self.frames+refs.frames+2⟩

structure PreparedFor (s : Archive M Sig) (p : Document M Sig) (out : Prepared M Sig) : Prop where
  expand : Expansion s out.state
  here : out.state.book.resolve p.id = some out.slot
  attached : Wired out.state.book p.refs out.links
  users : out.state.book.people.used ≤ s.book.people.used + 1 + p.refs.length
  records : out.state.book.files ≤ s.book.files + 1 + p.refs.length
  bits : out.state.book.bits ≤ s.book.bits + wireBits p
  cost : out.frames ≤ 6*wireBits p + 23*p.refs.length + 24

theorem prepare_spec (ok : Valid s) (p : Document M Sig) : PreparedFor s p (s.prepare p) := by
  let a := s.book.openName p.id
  obtain ⟨add,people,bits,cost⟩ := Book.openName_spec ok.book p.id
  have expand := blank_spec ok add
  have hit : (s.blank a).book.resolve p.id = some a.slot := add.hit
  have who := ((Book.locate_iff ..).mp hit).1
  have linked := tie_spec expand.valid who (fields p)
  refine ⟨expand.trans linked.expand, linked.expand.grows.address hit,?_,?_,?_,?_,?_⟩
  · rw [refs_eq]
    exact linked.attached
  · have later := linked.users
    rw [field_count] at later
    exact later.trans (Nat.add_le_add_right people _)
  · have later := linked.records
    rw [field_count] at later
    have now := add.number
    apply later.trans
    change a.book.files + _ ≤ _
    dsimp only [a]
    split at now <;> omega
  · have later := linked.bits
    exact later.trans ((Nat.add_le_add_right bits _).trans (Nat.add_assoc ..).le)
  · have later := linked.cost
    rw [field_count] at later
    change a.frames + ((s.blank a).tie a.slot.who (fields p)).frames + 2 ≤ _
    dsimp only [wireBits,a] at later ⊢
    omega

theorem ref_length_le (rs : List (Ref (Fin M))) : rs.length ≤ (rs.map refBits).sum := by
  induction rs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have one : 1 ≤ refBits x := by
      cases x <;> simp only [refBits,weight] <;> omega
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem refs_le (p : Document M Sig) : p.refs.length + 1 ≤ wireBits p := by
  have len := ref_length_le (fields p)
  rw [field_count] at len
  unfold wireBits weight
  omega

end BeeKEMVariants.Dynamic.Directory.Archive
