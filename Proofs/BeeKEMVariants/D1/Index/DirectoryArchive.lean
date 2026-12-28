module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryName

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

open Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {M : Nat} {Sig : Type}

abbrev Id (M : Nat) := Ptr (Fin M)
abbrev Document (M : Nat) (Sig : Type) := Packet (Fin M) Sig

def fields : Document M Sig → List (Ref (Fin M))
  | .real h => h.refs
  | .aux p => p.body

theorem refs_eq (p : Document M Sig) : p.refs = (fields p).map (ptr (signer p.id)) := by
  cases p <;> rfl

theorem field_count (p : Document M Sig) : (fields p).length = p.refs.length := by
  rw [refs_eq,List.length_map]

def wireBits (p : Document M Sig) := weight p.id + ((fields p).map refBits).sum

structure Record (M : Nat) (Sig : Type) where
  packet : Document M Sig
  links : List Handle
  ready : Bool

structure Archive (M : Nat) (Sig : Type) where
  book : Book
  cell : Handle → Option (Record M Sig)

namespace Archive

def empty (M : Nat) (Sig : Type) : Archive M Sig := ⟨.empty,fun _ ↦ none⟩

def read (s : Archive M Sig) (q : Id M) : Option (Record M Sig) :=
  (s.book.resolve q).bind s.cell

def lookup (s : Archive M Sig) (q : Id M) : Option (Record M Sig) × Nat :=
  let atName := s.book.search q
  (atName.1.bind s.cell,atName.2+1)

def present (a : Record M Sig) : Option (List (Id M)) :=
  if a.ready then some a.packet.refs else none

def cache (s : Archive M Sig) : Cache (Fin M) := fun q ↦ (s.read q).bind present

def Wired (book : Book) (qs : List (Id M)) (hs : List Handle) : Prop :=
  List.Forall₂ (fun q h ↦ book.resolve q = some h) qs hs

structure Valid (s : Archive M Sig) : Prop where
  book : s.book.Valid
  id : ∀ {h a}, s.cell h = some a → s.book.resolve a.packet.id = some h
  links : ∀ {h a}, s.cell h = some a → Wired s.book a.packet.refs a.links

structure Expansion (s v : Archive M Sig) : Prop where
  valid : Valid v
  grows : s.book.Extends v.book
  same : v.cell = s.cell

variable {s u v : Archive M Sig} {h : Handle} {a : Record M Sig} {p q : Id M}
    {b c : Book} {qs : List (Id M)} {hs : List Handle}

theorem Wired.more (wire : Wired b qs hs) (ext : b.Extends c) : Wired c qs hs :=
  wire.imp (fun _ _ hit ↦ ext.address hit)

theorem valid_empty (M : Nat) (Sig : Type) : Valid (empty M Sig) :=
  ⟨Book.valid_empty,fun h ↦ by contradiction,fun h ↦ by contradiction⟩

theorem Valid.live (ok : Valid s) (occ : s.cell h = some a) : s.book.live h :=
  ok.book.hit (ok.id occ)

theorem Valid.lookup (ok : Valid s) (q : Id M) : (s.lookup q).1 = s.read q ∧
    (s.lookup q).2 ≤ 4*weight q + 13 := by
  obtain ⟨hit,cost⟩ := ok.book.search q
  exact ⟨congrArg (·.bind s.cell) hit,Nat.succ_le_succ cost⟩

theorem Valid.key (ok : Valid s) (hit : s.read q = some a) : a.packet.id = q := by
  obtain ⟨k,found,store⟩ := Option.bind_eq_some_iff.mp hit
  exact ok.book.resolve_unique (ok.id store) found

theorem Valid.empty_at (ok : Valid s) (absent : ¬s.book.live h) : s.cell h = none := by
  cases eq : s.cell h with
  | none => rfl
  | some y => exact False.elim (absent (ok.live eq))

theorem extend (ok : Valid s) (book : v.book.Valid) (grows : s.book.Extends v.book)
    (same : v.cell = s.cell) : Expansion s v := by
  refine ⟨⟨book,?_,?_⟩,grows,same⟩
  · intro k r found
    rw [same] at found
    exact grows.address (ok.id found)
  · intro k r found
    rw [same] at found
    exact (ok.links found).more grows

theorem Expansion.id (ok : Valid s) : Expansion s s := ⟨ok,.id _,rfl⟩

theorem Expansion.trans (a : Expansion s u) (b : Expansion u v) : Expansion s v :=
  ⟨b.valid,a.grows.trans b.grows,b.same.trans a.same⟩

theorem Expansion.read_eq (grow : Expansion s v) (ok : Valid s) (q : Id M) :
    v.read q = s.read q := by
  unfold read
  cases prev : s.book.resolve q with
  | some k => rw [grow.grows.address prev,grow.same]
  | none =>
    cases actual : v.book.resolve q with
    | none => rfl
    | some k =>
      have absent : ¬s.book.live k := by
        intro live
        have old := ok.book.back grow.valid.book grow.grows live actual
        rw [prev] at old
        contradiction
      exact grow.same ▸ ok.empty_at absent

theorem Expansion.cache_eq (grow : Expansion s v) (ok : Valid s) : v.cache = s.cache :=
  funext fun q ↦ congrArg (·.bind present) (grow.read_eq ok q)

def blank (s : Archive M Sig) (o : Book.Result) : Archive M Sig :=
  ⟨o.book, if o.fresh then Function.update s.cell o.slot none else s.cell⟩

theorem blank_spec {o : Book.Result} (ok : Valid s) (r : Book.Bound s.book p o) :
    Expansion s (s.blank o) := by
  apply extend ok r.valid r.grows
  simp only [blank]
  split
  · rename_i fresh
    have absent := ok.empty_at (r.fresh.mp fresh)
    rw [← absent,Function.update_eq_self]
  rfl

end Archive
end BeeKEMVariants.Dynamic.Directory
