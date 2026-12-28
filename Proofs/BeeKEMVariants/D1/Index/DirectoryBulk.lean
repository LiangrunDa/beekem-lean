module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryPath

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Archive

open Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {M : Nat} {Sig : Type} {s u : Archive M Sig} {p : Document M Sig}
    {o : Intake M Sig} {pool : Document M Sig → Prop}

theorem Registered.miss (r : Registered s p o) (ok : Valid s) (q : Id M) :
    o.state.read q = none ↔ q ≠ p.id ∧ s.read q = none := by
  constructor
  · intro gap
    constructor
    · intro same
      rw [same,read,r.here,Option.bind_some,r.saved] at gap
      contradiction
    cases old : s.read q with
    | none => rfl
    | some a =>
      obtain ⟨k,slot,occ⟩ := Option.bind_eq_some_iff.mp old
      rw [read,r.grows.address slot,Option.bind_some,r.retains ok occ] at gap
      contradiction
  rintro ⟨ne,absent⟩
  cases hit : o.state.read q with
  | none => rfl
  | some a =>
    obtain ⟨k,slot,occ⟩ := Option.bind_eq_some_iff.mp hit
    have diff : k ≠ o.slot := fun e ↦ ne
      (r.valid.book.resolve_unique (slot.trans (congrArg some e)) r.here)
    rw [r.old _ diff] at occ
    have old := ok.book.back r.valid.book r.grows (ok.live occ) slot
    rw [read,old,Option.bind_some,occ] at absent
    contradiction

structure Loaded (M : Nat) (Sig : Type) where
  state : Archive M Sig
  frames : Nat

def load (s : Archive M Sig) : List (Document M Sig) → Loaded M Sig
  | [] => ⟨s,1⟩
  | p :: ps =>
    let a := s.register p
    let rest := a.state.load ps
    ⟨rest.state,a.frames+rest.frames+1⟩

def newDocs (s : Archive M Sig) : List (Document M Sig) → List (Document M Sig)
  | [] => []
  | p :: ps =>
    let a := s.register p
    let rest := a.state.newDocs ps
    if a.added then p :: rest else rest

def mentions (ps : List (Document M Sig)) := (ps.map (fun p ↦ p.refs.length)).sum

def charged (ps : List (Document M Sig)) := (ps.map wireBits).sum

structure Census (s : Archive M Sig) (ps : List (Document M Sig)) (out : Loaded M Sig) :
    Prop where
  valid : out.state.Valid
  grows : s.book.Extends out.state.book
  cache : out.state.cache = s.cache
  leaves : out.state.book.files ≤ s.book.files + (s.newDocs ps).length + mentions (s.newDocs ps)
  users : out.state.book.people.used ≤ s.book.people.used +
    (s.newDocs ps).length + mentions (s.newDocs ps)
  words : out.state.book.bits ≤ s.book.bits + charged (s.newDocs ps)
  cost : out.frames ≤ 51*charged ps + 1

theorem census (ok : Valid s) (ps : List (Document M Sig)) : Census s ps (s.load ps) := by
  induction ps generalizing s with
  | nil => exact ⟨ok,.id _,rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | cons p ps ih =>
    have first := register_spec ok p
    obtain ⟨valid,grow,cache,leaves,users,words,cost⟩ := ih first.valid
    have one := first.charge
    have count := refs_le p
    refine ⟨valid,first.grows.trans grow,cache.trans first.cache,?_,?_,?_,?_⟩
    · have n := first.leaves
      simp only [load,newDocs,mentions] at leaves ⊢
      cases flag : (s.register p).added <;>
        simp only [flag,Bool.false_eq_true,ite_false,ite_true,
          List.length_cons,List.map_cons,List.sum_cons] at n ⊢ <;> omega
    · have n := first.users
      simp only [load,newDocs,mentions] at users ⊢
      cases flag : (s.register p).added <;>
        simp only [flag,Bool.false_eq_true,ite_false,ite_true,
          List.length_cons,List.map_cons,List.sum_cons] at n ⊢ <;> omega
    · have n := first.bits
      simp only [load,newDocs,charged] at words ⊢
      cases flag : (s.register p).added <;>
        simp only [flag,Bool.false_eq_true,ite_false,ite_true,
          List.map_cons,List.sum_cons] at n ⊢ <;> omega
    · simp only [load,charged,List.map_cons,List.sum_cons] at cost ⊢
      omega

theorem new_mem (ok : Valid s) (ps : List (Document M Sig)) (q : Id M) :
    q ∈ (s.newDocs ps).map Packet.id ↔ q ∈ ps.map Packet.id ∧ s.read q = none := by
  induction ps generalizing s with
  | nil => simp [newDocs]
  | cons p ps ih =>
    have first := register_spec ok p
    dsimp only [newDocs]
    cases flag : (s.register p).added with
    | false =>
      have skip : ¬s.read p.id = none := fun eq ↦ Bool.false_ne_true (flag.symm.trans (first.first.mpr eq))
      simp only [Bool.false_eq_true,ite_false,ih first.valid,first.miss ok,List.map_cons,List.mem_cons]
      by_cases same : q = p.id <;> simp [same,skip]
    | true =>
      have yes := first.first.mp flag
      simp only [ite_true,List.map_cons,List.mem_cons,ih first.valid,first.miss ok]
      by_cases same : q = p.id <;> simp [same,yes]

theorem new_nodup (ok : Valid s) (ps : List (Document M Sig)) :
    ((s.newDocs ps).map Packet.id).Nodup := by
  induction ps generalizing s with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    have first := register_spec ok p
    dsimp only [newDocs]
    split
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih first.valid⟩
      rw [new_mem first.valid,first.miss ok]
      simp
    exact ih first.valid

theorem distinct (ps : List (Document M Sig)) :
    ((empty M Sig).newDocs ps).length = (ps.map Packet.id).toFinset.card := by
  let s := empty M Sig
  have ok : Valid s := valid_empty _ _
  have eq : ((s.newDocs ps).map Packet.id).toFinset = (ps.map Packet.id).toFinset := by
    ext q
    rw [List.mem_toFinset,List.mem_toFinset,new_mem ok]
    exact and_iff_left (by rfl)
  rw [← eq,List.toFinset_card_of_nodup (new_nodup ok _),List.length_map]

end BeeKEMVariants.Dynamic.Directory.Archive
