module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryBulk

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Archive

open Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {M : Nat} {Sig : Type} {s : Archive M Sig} {h : Handle} {a : Record M Sig}
    {ps : List (Document M Sig)} {pool : Document M Sig → Prop}

theorem sublist (s : Archive M Sig) (ps : List (Document M Sig)) : List.Sublist (s.newDocs ps) ps := by
  induction ps generalizing s with
  | nil => exact .slnil
  | cons p ps ih =>
    dsimp only [newDocs]
    split
    · exact .cons_cons _ (ih _)
    exact .cons _ (ih _)

theorem contains (ok : Valid s) (occ : s.cell h = some a) (ps : List (Document M Sig)) :
    (s.load ps).state.cell h = some a := by
  induction ps generalizing s with
  | nil => exact occ
  | cons p ps ih =>
    have first := register_spec ok p
    exact ih first.valid (first.retains ok occ)

theorem addressable (ok : Valid s) {p : Document M Sig} (mem : p ∈ s.newDocs ps) :
    let t := (s.load ps).state
    ∃ h a, t.book.resolve p.id = some h ∧ t.cell h = some a ∧
      a.packet = p ∧ a.links.length = p.refs.length ∧ Wired t.book p.refs a.links := by
  induction ps generalizing s with
  | nil => cases mem
  | cons x xs ih =>
    have first := register_spec ok x
    dsimp only [newDocs] at mem
    cases flag : (s.register x).added with
    | false =>
      rw [flag,ite_eq_right Bool.false_ne_true] at mem
      exact ih first.valid mem
    | true =>
      simp only [flag,ite_true,List.mem_cons] at mem
      rcases mem with rfl | old
      · have same := (first.fresh flag).1
        have links := first.attached
        rw [same] at links
        have grow := (census first.valid xs).grows
        exact ⟨_,_,grow.address first.here,contains first.valid first.saved xs,same,
          links.length_eq.symm,links.more grow⟩
      exact ih first.valid old

theorem load_origin (ok : Valid s) (old : Origin pool s) (source : ∀ p ∈ ps, pool p) :
    Origin pool (s.load ps).state := by
  induction ps generalizing s with
  | nil => exact old
  | cons p ps ih =>
    have first := register_spec ok p
    intro k r occ
    exact ih first.valid (first.origin old (source _ List.mem_cons_self))
      (fun _ mem ↦ source _ (List.mem_cons_of_mem _ mem)) occ

theorem bounded_refs {d : Nat} (limit : ∀ p ∈ ps, p.refs.length ≤ d) :
    mentions ps ≤ d * ps.length := by
  induction ps with
  | nil => simp [mentions]
  | cons p ps ih =>
    have head := limit _ List.mem_cons_self
    have tail := ih (fun q h ↦ limit q (List.mem_cons_of_mem _ h))
    rw [mentions,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    unfold mentions at tail
    omega

def recordCount (ps : List (Document M Sig)) := (ps.map Packet.id).toFinset.card
def linkCount (ps : List (Document M Sig)) := mentions ((empty M Sig).newDocs ps)

theorem empty_space (ps : List (Document M Sig)) :
    let start := empty M Sig
    let b := (start.load ps).state.book
    let v := recordCount ps
    let r := linkCount ps
    b.files ≤ v+r ∧ b.people.used ≤ v+r ∧ b.forks ≤ b.people.used + b.files ∧
    b.bits ≤ charged (start.newDocs ps) ∧ (start.load ps).frames ≤ 51*charged ps + 1 := by
  have a := census (valid_empty M Sig) ps
  have records := a.leaves
  have people := a.users
  have words := a.words
  have zero : (empty M Sig).book.files = 0 ∧ (empty M Sig).book.people.used = 0 ∧
      (empty M Sig).book.bits = 0 := by
    simp [empty,Book.empty,Book.files,Book.bits,Index.empty,Index.bits]
  rw [zero.1,Nat.zero_add,distinct] at records
  rw [zero.2.1,Nat.zero_add,distinct] at people
  rw [zero.2.2,Nat.zero_add] at words
  exact ⟨records,people,a.valid.book.forks_le,words,a.cost⟩

theorem binary_space (limit : ∀ p ∈ ps, p.refs.length ≤ 2) :
    ((empty M Sig).load ps).state.book.files ≤ 3*recordCount ps := by
  have count := bounded_refs (ps := (empty M Sig).newDocs ps)
    (fun p h ↦ limit p ((sublist _ _).subset h))
  rw [distinct] at count
  apply (empty_space ps).1.trans
  unfold recordCount linkCount
  omega

end BeeKEMVariants.Dynamic.Directory.Archive
