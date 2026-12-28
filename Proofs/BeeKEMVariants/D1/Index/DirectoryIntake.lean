module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryFields

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Wire

open Proofs.BeeKEM.Security.PPT (Word)
open D1Wire.Meta

variable {M : Nat} {s : Archive M Unit}

structure Target (M : Nat) where
  state : Archive M Unit
  id : Option Nat
  frames : Nat

def identify (s : Archive M Unit) : Option (Fin M) → Target M
  | none => ⟨s,none,1⟩
  | some y =>
    let a := s.book.enroll (person y)
    ⟨⟨a.book,s.cell⟩,some a.id,a.frames⟩

theorem identify_spec (ok : s.Valid) (y : Option (Fin M)) :
    let a := identify s y
    s.Expansion a.state ∧
    a.id = (y.bind fun z ↦ a.state.book.people.lookup (person z)) ∧
    a.state.book.files = s.book.files ∧ a.state.book.people.used ≤ s.book.people.used + 1 ∧
    a.state.book.bits ≤ s.book.bits + personBits y ∧ a.frames ≤ 6*personBits y + 10 := by
  cases y with
  | none => exact ⟨.id ok,rfl,rfl,Nat.le_succ _,le_rfl,show 1 ≤ 10 by decide⟩
  | some y =>
    have added := Book.enroll_spec ok.book (person y)
    refine ⟨Archive.extend ok added.valid added.grows rfl,added.found.symm,added.count,?_,?_,?_⟩
    · exact added.number.trans_le (Nat.add_le_add_left (by split <;> omega) _)
    · have space := added.space
      rw [person_size] at space
      dsimp only [identify,personBits]
      split at space <;> omega
    have cost := added.charge
    rw [person_size] at cost
    exact cost

structure ReadyInput (M : Nat) where
  state : Archive M Unit
  slot : Handle
  target : Option Nat
  positions : List (Option Handle)
  added : Bool
  frames : Nat

def process (s : Archive M Unit) (v : Frame (Fin M)) : ReadyInput M :=
  let person := identify s (who v)
  let r := person.state.register (cachePacket v)
  let extra := positions r.state.book (names v)
  ⟨r.state,r.slot,person.id,extra.1,r.added,person.frames+r.frames+extra.2+2⟩

structure Processed (s : Archive M Unit) (v : Frame (Fin M)) (out : ReadyInput M) : Prop where
  valid : out.state.Valid
  grows : s.book.Extends out.state.book
  cache : out.state.cache = s.cache
  packet : out.state.book.resolve (cachePacket v).id = some out.slot
  content : ∃ a, out.state.cell out.slot = some a ∧ a.packet.id = (cachePacket v).id ∧
    Archive.Wired out.state.book a.packet.refs a.links
  target : out.target = ((who v).bind fun z ↦ out.state.book.people.lookup (person z))
  leaves : out.positions = (names v).map (fun e ↦ out.state.book.resolve (.inl e))
  added : out.added = true ↔ s.read (cachePacket v).id = none
  records : out.state.book.files ≤ s.book.files +
    (if out.added then 1+(cachePacket v).refs.length else 0)
  users : out.state.book.people.used ≤ s.book.people.used + 1 +
    (if out.added then 1+(cachePacket v).refs.length else 0)
  bits : out.state.book.bits ≤ s.book.bits + personBits (who v) + wireBits (cachePacket v)
  cost : out.frames ≤ 6*personBits (who v) + 50*wireBits (cachePacket v) +
    13*leafBits (names v) + 13

theorem process_spec (ok : s.Valid) (v : Frame (Fin M)) : Processed s v (process s v) := by
  let a := identify s (who v)
  let body := cachePacket v
  let r := a.state.register body
  obtain ⟨grow,id,files,users,space,cost⟩ := identify_spec ok (who v)
  have done : Archive.Registered a.state body r := Archive.register_spec grow.valid body
  obtain ⟨slots,charge⟩ := positions_spec done.valid.book (names v)
  refine ⟨done.valid,grow.grows.trans done.grows,done.cache.trans (grow.cache_eq ok),
    done.here,⟨_,done.saved,done.name,done.attached⟩,?_,slots,?_,?_,?_,?_,?_⟩
  · change a.id = (who v).bind (fun z ↦ r.state.book.people.lookup (person z))
    cases eq : who v with
    | none =>
      dsimp only [a]
      rw [eq]
      rfl
    | some y =>
      have known : a.state.book.people.lookup (person y) =
          some (s.book.enroll (person y)).id := by
        dsimp only [a]
        rw [eq]
        exact (Book.enroll_spec ok.book _).found
      have found := done.grows.person known
      change a.id = r.state.book.people.lookup (person y)
      rw [found]
      dsimp only [a]
      rw [eq]
      rfl
  · exact done.first.trans (by rw [grow.read_eq ok])
  · have lim := done.leaves
    change a.state.book.files = s.book.files at files
    rw [files] at lim
    exact lim
  · exact done.users.trans (Nat.add_le_add_right users _)
  · have lim := done.bits
    change a.state.book.bits ≤ s.book.bits + personBits (who v) at space
    change r.state.book.bits ≤ s.book.bits + personBits (who v) + wireBits body
    split at lim <;> omega
  · have cap := done.charge
    change a.frames + r.frames + (positions r.state.book (names v)).2 + 2 ≤
      6*personBits (who v) + 50*wireBits body + 13*leafBits (names v) + 13
    change a.frames ≤ _ at cost
    omega

theorem process_price (x : Fin M) (ok : s.Valid) (v : Frame (Fin M)) :
    (process s v).frames ≤ 63*metadataBits x v.info := by
  have price := (process_spec ok v).cost
  have sum := combined_bits x v
  have nonempty := Archive.refs_le (cachePacket v)
  omega

def collect (s : Archive M Unit) : Option (Frame (Fin M)) → Archive M Unit × Nat
  | none => (s,1)
  | some v =>
    let out := process s v
    (out.state,out.frames+1)

theorem rejected (s : Archive M Unit) {x : Fin M} {auth : Auth M} {group u : Word}
    (bad : accept x auth group u = none) :
    collect s (accept x auth group u) = (s,1) := by rw [bad,collect]

theorem collect_spec (ok : s.Valid) (x : Fin M) (auth : Auth M) (group u : Word) :
    let out := collect s (accept x auth group u)
    out.1.Valid ∧ s.book.Extends out.1.book ∧ out.1.cache = s.cache ∧
    out.2 ≤ 63*u.length+1 ∧ out.1.book.bits ≤ s.book.bits + u.length := by
  cases flag : accept x auth group u with
  | none => exact ⟨ok,.id _,rfl,Nat.le_add_left 1 _,Nat.le_add_right ..⟩
  | some v =>
    have paid := process_price x ok v
    have spec := process_spec ok v
    have inc := spec.bits
    have fieldBits := combined_bits x v
    have size := length_exact x v
    rw [((accept_iff ..).mp flag).1.1.2] at size
    exact ⟨spec.valid,spec.grows,spec.cache, Nat.succ_le_succ (paid.trans (by omega)),
      inc.trans (by omega)⟩

end BeeKEMVariants.Dynamic.Directory.Wire
