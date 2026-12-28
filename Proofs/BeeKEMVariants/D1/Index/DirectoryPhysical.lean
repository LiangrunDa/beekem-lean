module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryDepot
public import Proofs.BeeKEMVariants.D1.Index.DirectoryReady

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Depot

variable {M : Nat} {Sig : Type} {s : Archive M Sig} {h : Depot M Sig}
    {k : Handle} {z : Record M Sig}

def write (h : Depot M Sig) (k : Handle) (a : Record M Sig) : Depot M Sig :=
  ⟨h.dirs,Function.update h.cell k (some a)⟩

theorem write_eq (ok : Layout s h) (k : Handle) (a : Record M Sig) :
    Layout (s.write k a) (h.write k a) := by
  refine ⟨ok.table,?_⟩
  intro j live
  by_cases eq : j = k
  · simp only [write,Archive.write,eq,Function.update_self]
  simp only [write,Archive.write,Function.update_of_ne eq,ok.cell _ live]

structure Intake (M : Nat) (Sig : Type) where
  state : Depot M Sig
  slot : Handle
  saved : Record M Sig
  added : Bool
  frames : Nat
  lines : Nat

def register (h : Depot M Sig) (p : Document M Sig) : Intake M Sig :=
  let old := h.fetch p.id
  match old.1 with
  | some (k,a) => ⟨h,k,a,false,old.2+1,0⟩
  | none =>
    let r := h.prepare p
    let a := Record.mk p r.links false
    ⟨r.state.write r.slot a,r.slot,a,true,old.2+r.frames+2,r.lines⟩

structure Receipt (p : Document M Sig) (r : Archive.Intake M Sig) (a : Intake M Sig) : Prop where
  layout : Layout r.state a.state
  slot : a.slot = r.slot
  saved : a.saved = r.saved
  added : a.added = r.added
  frames : a.frames = r.frames
  lines : a.lines ≤ if r.added then 4*(p.refs.length+1) else 0

theorem register_eq (ok : Layout s h) (v : s.Valid) (p : Document M Sig) :
    Receipt p (s.register p) (h.register p) := by
  simp only [register,Archive.register,fetch_eq ok v]
  cases found : (s.fetch p.id).1 with
  | none =>
    obtain ⟨layout,slot,links,steps,writes⟩ := prepare_eq ok v p
    simp only [slot,links,steps]
    exact ⟨write_eq layout _ _,rfl,rfl,rfl,rfl,writes⟩
  | some pair =>
    obtain ⟨i,a⟩ := pair
    exact ⟨ok,rfl,rfl,rfl,rfl,le_rfl⟩

def inspect (h : Depot M Sig) : List Handle → Bool × Nat
  | [] => (true,0)
  | k :: ks =>
    match h.cell k with
    | none => (false,1)
    | some a =>
      if a.ready then
        let more := h.inspect ks
        (more.1,more.2+1)
      else (false,1)

theorem inspect_eq (ok : Layout s h) (v : s.Valid) {ps : List (Id M)} {ks : List Handle}
    (attached : Archive.Wired s.book ps ks) :
    h.inspect ks = s.inspect ks := by
  induction attached with
  | nil => rfl
  | cons found _ ih =>
    simp only [inspect,Archive.inspect,ok.cell _ (v.book.hit found),ih]
    rfl

structure Delivery (M : Nat) (Sig : Type) where
  state : Depot M Sig
  success : Bool
  frames : Nat

def release (h : Depot M Sig) (k : Handle) : Delivery M Sig :=
  match h.cell k with
  | none => ⟨h,false,1⟩
  | some a =>
    let test := h.inspect a.links
    let out := if test.1 then h.write k {a with ready := true} else h
    ⟨out,test.1,test.2+2⟩

structure Released (r : Archive.Delivery M Sig) (a : Delivery M Sig) : Prop where
  layout : Layout r.state a.state
  success : a.success = r.success
  frames : a.frames = r.frames

theorem release_eq (ok : Layout s h) (v : s.Valid) (live : s.book.live k) :
    Released (s.release k) (h.release k) := by
  simp only [release,Archive.release,ok.cell _ live]
  cases hit : s.cell k with
  | none => exact ⟨ok,rfl,rfl⟩
  | some a =>
    simp only [inspect_eq ok v (v.links hit)]
    split
    · exact ⟨write_eq ok _ _,rfl,rfl⟩
    exact ⟨ok,rfl,rfl⟩

theorem registered (ok : Layout s h) (v : s.Valid) (p : Document M Sig) :
    let a := h.register p
    let r := s.register p
    Receipt p r a ∧ a.state.cell a.slot = some a.saved ∧
      a.frames ≤ 50*wireBits p ∧ a.lines ≤ 4*wireBits p ∧
      (a.added = false → a.state = h ∧ a.lines = 0) := by
  have step := register_eq ok v p
  have bound := Archive.register_spec v p
  refine ⟨step,?_,step.frames.trans_le bound.charge,step.lines.trans ?_,?_⟩
  · rw [step.slot,step.saved,step.layout.cell _ (bound.valid.live bound.saved),bound.saved]
  · have refs := Archive.refs_le p
    split <;> omega
  simp only [register]
  split
  · exact fun _ ↦ ⟨rfl,rfl⟩
  exact fun bad ↦ False.elim (Bool.false_ne_true bad.symm)

end BeeKEMVariants.Dynamic.Directory.Depot
