module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryStable
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

structure Handle where
  who : Nat
  ticket : Nat
  deriving DecidableEq

structure Book where
  people : Index
  folder : Nat → Index

namespace Book

def empty : Book := ⟨Index.empty, fun _ ↦ Index.empty⟩

def files (s : Book) := ∑ i ∈ Finset.range s.people.used, (s.folder i).used
def bits (s : Book) := s.people.bits + ∑ i ∈ Finset.range s.people.used, (s.folder i).bits
def forks (s : Book) := s.people.branches + ∑ i ∈ Finset.range s.people.used, (s.folder i).branches

def live (s : Book) (h : Handle) :=
  h.who < s.people.used ∧ h.ticket < (s.folder h.who).used

def locate (s : Book) (x t : Bits) : Option Handle :=
  (s.people.lookup x).bind fun i ↦ ((s.folder i).lookup t).map (Handle.mk i)

theorem locate_iff (s : Book) (x t : Bits) (h : Handle) :
    s.locate x t = some h ↔ s.people.lookup x = some h.who ∧
      (s.folder h.who).lookup t = some h.ticket := by
  cases h with
  | mk u v =>
    cases p : s.people.lookup x <;> simp [locate,p,Option.map_eq_some_iff]
    aesop

def query (s : Book) (x t : Bits) : Option Handle × Nat :=
  let owner := s.people.read x
  match owner.1 with
  | none => (none,owner.2+1)
  | some i =>
    let out := (s.folder i).read t
    (out.1.map (Handle.mk i),owner.2+out.2+2)

structure Valid (s : Book) : Prop where
  people : s.people.Valid
  office : ∀ i < s.people.used, (s.folder i).Valid

structure Extends (s u : Book) : Prop where
  person : ∀ {x i}, s.people.lookup x = some i → u.people.lookup x = some i
  hit : ∀ {x t h}, s.locate x t = some h → u.locate x t = some h
  live : ∀ {h}, s.live h → u.live h

variable {s u v : Book} {x y t z : Bits} {h : Handle} {i : Nat}

theorem Extends.id (s : Book) : Extends s s := ⟨fun a ↦ a,fun a ↦ a,fun a ↦ a⟩

theorem Extends.trans (a : Extends s u) (b : Extends u v) : Extends s v :=
  ⟨fun h ↦ b.person (a.person h),fun h ↦ b.hit (a.hit h),fun h ↦ b.live (a.live h)⟩

theorem valid_empty : Valid empty := ⟨Index.valid_empty,fun _ _ ↦ Index.valid_empty⟩

theorem Valid.hit (ok : Valid s) (found : s.locate x t = some h) : s.live h := by
  obtain ⟨p,f⟩ := (locate_iff ..).mp found
  have a := ok.people.bound p
  exact ⟨a,(ok.office h.who a).bound f⟩

theorem Valid.unique (ok : Valid s) (left : s.locate x t = some h)
    (right : s.locate y z = some h) : x = y ∧ t = z := by
  obtain ⟨p,f⟩ := (locate_iff ..).mp left
  obtain ⟨q,g⟩ := (locate_iff ..).mp right
  exact ⟨ok.people.unique p q,(ok.office _ (ok.people.bound p)).unique f g⟩

theorem Valid.live_iff (ok : Valid s) (h : Handle) :
    s.live h ↔ ∃ x t, s.locate x t = some h := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨x,p⟩ := ok.people.all _ a
    obtain ⟨t,q⟩ := (ok.office _ a).all _ b
    exact ⟨x,t,(locate_iff ..).mpr ⟨p,q⟩⟩
  rintro ⟨x,t,eq⟩
  exact ok.hit eq

theorem Valid.query_spec (ok : Valid s) (x t : Bits) :
    (s.query x t).1 = s.locate x t ∧ (s.query x t).2 ≤ 4*(x.size+t.size) + 12 := by
  have top := ok.people.read_cost x
  dsimp only [query,locate,Index.lookup]
  cases eq : (s.people.read x).1 with
  | none =>
    refine ⟨rfl,?_⟩
    change (s.people.read x).2 + 1 ≤ _
    unfold span at top
    omega
  | some i =>
    have sub := (ok.office i (ok.people.bound eq)).read_cost t
    refine ⟨rfl,?_⟩
    change (s.people.read x).2 + ((s.folder i).read t).2 + 2 ≤ _
    unfold span at top sub
    omega

theorem Valid.forks_le (ok : Valid s) : s.forks ≤ s.people.used + s.files := by
  rw [forks,files,ok.people.space]
  refine Nat.add_le_add (Nat.sub_le ..) (Finset.sum_le_sum ?_)
  intro i hi
  rw [(ok.office _ (Finset.mem_range.mp hi)).space]
  exact Nat.sub_le ..

end Book
end BeeKEMVariants.Dynamic.Directory
