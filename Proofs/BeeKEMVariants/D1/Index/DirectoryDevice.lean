module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryBounds
public import Proofs.BeeKEMVariants.D1.Index.DirectoryReserve

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

structure Device where
  people : Heap
  folder : Nat → Heap

namespace Device

structure Layout (s : Book) (h : Device) : Prop where
  people : Heap.Layout s.people h.people
  folder : ∀ i < s.people.used, Heap.Layout (s.folder i) (h.folder i)

variable {s : Book} {h : Device} {i : Nat} {x : Bits}

def empty (m : Memory) (f : Nat → Heap) : Device := ⟨.empty m,f⟩

theorem initial (m : Memory) (f : Nat → Heap) : Layout Book.empty (empty m f) :=
  ⟨Heap.initial _, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩

def query (h : Device) (x t : Bits) : Option Handle × Nat :=
  let owner := h.people.read x
  match owner.1 with
  | none => (none,owner.2+1)
  | some i =>
    let out := (h.folder i).read t
    (out.1.map (Handle.mk i),owner.2+out.2+2)

theorem query_eq (ok : Layout s h) (v : s.Valid) (x t : Bits) :
    h.query x t = s.query x t := by
  simp only [query,Book.query,Heap.read_eq ok.people v.people]
  cases key : (s.people.read x).1 with
  | none => rfl
  | some i =>
    have b := v.people.bound key
    simp only [Heap.read_eq (ok.folder i b) (v.office _ b)]

structure Issued (α : Type) where
  state : Device
  slot : α
  fresh : Bool
  frames : Nat
  lines : Nat

def enroll (h : Device) (x : Bits) : Issued Nat :=
  let p := h.people.command x
  let localRoots := if p.fresh then
    Function.update h.folder p.slot (Heap.empty (h.folder p.slot).mem) else h.folder
  ⟨⟨h.people.commit x p,localRoots⟩,p.slot,p.fresh,p.steps+2,p.lines.length⟩

structure Enrolled (a : Issued Nat) (p : Book.Person) : Prop where
  layout : Layout p.book a.state
  slot : a.slot = p.id
  fresh : a.fresh = p.fresh
  frames : a.frames = p.frames
  lines : a.lines ≤ 2

theorem enroll_eq (ok : Layout s h) (v : s.Valid) (x : Bits) :
    Enrolled (h.enroll x) (s.enroll x) := by
  have done := Heap.execute ok.people v.people x
  have recd := Book.enroll_spec v x
  refine ⟨⟨done.layout,?_⟩,done.slot,done.fresh,congrArg (·+2) done.steps,done.writes⟩
  intro j hj
  rw [recd.number] at hj
  by_cases old : j < s.people.used
  · rw [recd.same _ old]
    simp only [enroll,done.slot,done.fresh]
    split
    · rename_i fresh
      have eq := (recd.init fresh).1
      change (s.people.intern x).slot = _ at eq
      rw [Function.update_of_ne (show j ≠ (s.people.intern x).slot by omega)]
      exact ok.folder j old
    exact ok.folder j old
  have fresh : (s.enroll x).fresh = true := by split at hj <;> first | assumption | omega
  obtain ⟨slot,clean⟩ := recd.init fresh
  have same : j = (s.enroll x).id := by rw [ite_eq_left fresh] at hj; omega
  rw [same,clean]
  change (s.people.intern x).fresh = true at fresh
  change Heap.Layout _ ((h.enroll x).state.folder (s.people.intern x).slot)
  simp only [enroll,done.fresh,done.slot,fresh,ite_true,Function.update_self]
  exact Heap.initial _

def reserveAt (h : Device) (i : Nat) (t : Bits) : Issued Handle :=
  let p := (h.folder i).command t
  let next := (h.folder i).commit t p
  ⟨⟨h.people,Function.update h.folder i next⟩,⟨i,p.slot⟩,p.fresh,p.steps+2,p.lines.length⟩

def reserve (h : Device) (x t : Bits) : Issued Handle :=
  let p := h.enroll x
  let q := p.state.reserveAt p.slot t
  {q with frames := q.frames+p.frames+1, lines := p.lines+q.lines}

structure Reserved (a : Issued Handle) (o : Book.Result) : Prop where
  layout : Layout o.book a.state
  slot : a.slot = o.slot
  fresh : a.fresh = o.fresh
  frames : a.frames = o.frames
  lines : a.lines ≤ 4

theorem reserveAt_eq (ok : Layout s h) (v : s.Valid)
    (b : i < s.people.used) (t : Bits) :
    Reserved (h.reserveAt i t) (s.reserveAt i t) ∧ (h.reserveAt i t).lines ≤ 2 := by
  have done := Heap.execute (ok.folder _ b) (v.office _ b) t
  refine ⟨⟨⟨ok.people,?_⟩,congrArg (Handle.mk i) done.slot,done.fresh,
    congrArg (·+2) done.steps,done.writes.trans (by decide)⟩,done.writes⟩
  intro j hj
  by_cases eq : j = i
  · simp only [eq,reserveAt,Book.reserveAt,Function.update_self]
    exact done.layout
  simp only [reserveAt,Book.reserveAt,Function.update_of_ne eq]
  exact ok.folder j hj

theorem reserve_eq (ok : Layout s h) (v : s.Valid) (x t : Bits) :
    Reserved (h.reserve x t) (s.reserve x t) := by
  have a := enroll_eq ok v x
  have valid := Book.enroll_spec v x
  obtain ⟨b,writes⟩ := reserveAt_eq a.layout valid.valid valid.bound t
  simp only [reserve,Book.reserve,a.slot]
  exact ⟨b.layout,b.slot,b.fresh,by rw [b.frames,a.frames],Nat.add_le_add a.lines writes⟩

end Device
end BeeKEMVariants.Dynamic.Directory
