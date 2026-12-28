module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryExecute
public import Proofs.BeeKEMVariants.D1.Index.DirectoryIntake

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Depot

open Proofs.BeeKEM.Variants.C1.Head.LocalName
open Proofs.BeeKEM.Security.PPT (Word)
open D1Wire.Meta

variable {M : Nat} {s : Archive M Unit} {h : Depot M Unit}

structure Target (M : Nat) where
  state : Depot M Unit
  id : Option Nat
  frames : Nat

def identify (h : Depot M Unit) : Option (Fin M) → Target M
  | none => ⟨h,none,1⟩
  | some y =>
    let a := h.dirs.enroll (person y)
    ⟨⟨a.state,h.cell⟩,some a.slot,a.frames⟩

theorem identify_eq (ok : Layout s h) (v : s.Valid) (y : Option (Fin M)) :
    let a := h.identify y
    let b := Wire.identify s y
    Layout b.state a.state ∧ a.id = b.id ∧ a.frames = b.frames := by
  cases y with
  | none => exact ⟨ok,rfl,rfl⟩
  | some y =>
    have done := Device.enroll_eq ok.table v.book (person y)
    have next := Book.enroll_spec v.book (person y)
    exact ⟨⟨done.layout, fun k live ↦ ok.cell k (next.same_live live)⟩,
      congrArg some done.slot,done.frames⟩

def positions (h : Depot M Unit) : List (Name (Fin M)) → List (Option Handle) × Nat
  | [] => ([],1)
  | e :: es =>
    let place := h.dirs.query (person e.1) (label (.inl e))
    let rest := h.positions es
    (place.1 :: rest.1,place.2 + rest.2 + 1)

theorem positions_eq (ok : Layout s h) (v : s.Valid) (es : List (Name (Fin M))) :
    h.positions es = Wire.positions s.book es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [positions,Wire.positions,ih,Device.query_eq ok.table v.book]
    rfl

structure ReadyInput (M : Nat) where
  state : Depot M Unit
  slot : Handle
  target : Option Nat
  positions : List (Option Handle)
  added : Bool
  frames : Nat

def process (h : Depot M Unit) (f : Frame (Fin M)) : ReadyInput M :=
  let a := h.identify (Wire.who f)
  let b := a.state.register (cachePacket f)
  let rows := b.state.positions (Wire.names f)
  ⟨b.state,b.slot,a.id,rows.1,b.added,a.frames+b.frames+rows.2+2⟩

structure Processed (a : Wire.ReadyInput M) (b : ReadyInput M) : Prop where
  layout : Layout a.state b.state
  slot : b.slot = a.slot
  target : b.target = a.target
  positions : b.positions = a.positions
  added : b.added = a.added
  frames : b.frames = a.frames

theorem process_eq (ok : Layout s h) (v : s.Valid) (f : Frame (Fin M)) :
    Processed (Wire.process s f) (h.process f) := by
  obtain ⟨layout,id,time⟩ := identify_eq ok v (Wire.who f)
  have first := (Wire.identify_spec v (Wire.who f)).1
  have done := register_eq layout first.valid (cachePacket f)
  have next := Archive.register_spec first.valid (cachePacket f)
  have rows := positions_eq done.layout next.valid (Wire.names f)
  refine ⟨done.layout,done.slot,id,congrArg Prod.fst rows,done.added,?_⟩
  simp only [process,Wire.process,time,done.frames,rows]

def collect (h : Depot M Unit) : Option (Frame (Fin M)) → Depot M Unit × Nat
  | none => (h,1)
  | some v =>
    let out := h.process v
    (out.state,out.frames+1)

theorem collect_eq (ok : Layout s h) (v : s.Valid) (f : Option (Frame (Fin M))) :
    Layout (Wire.collect s f).1 (h.collect f).1 ∧ (h.collect f).2 = (Wire.collect s f).2 := by
  cases f with
  | none => exact ⟨ok,rfl⟩
  | some f =>
    have done := process_eq ok v f
    exact ⟨done.layout,congrArg (·+1) done.frames⟩

def run (h : Depot M Unit) : List (Option (Frame (Fin M))) → Depot M Unit × Nat
  | [] => (h,1)
  | f :: rest =>
    let step := h.collect f
    let next := step.1.run rest
    (next.1,step.2+next.2+1)

theorem run_spec (ok : Layout s h) (v : s.Valid) (x : Fin M) (auth : Auth M)
    (group : Word) (us : List Word) :
    let out := h.run (us.map (accept x auth group))
    let total := (us.map List.length).sum
    ∃ t, Layout t out.1 ∧ t.Valid ∧ s.book.Extends t.book ∧ t.cache = s.cache ∧
      out.2 ≤ 63*total+2*us.length+1 ∧ t.book.bits ≤ s.book.bits+total := by
  induction us generalizing s h with
  | nil => exact ⟨s,ok,v,.id _,rfl,le_rfl,le_rfl⟩
  | cons u us ih =>
    obtain ⟨layout,frames⟩ := collect_eq ok v (accept x auth group u)
    obtain ⟨valid,grow,same,cost,bits⟩ := Wire.collect_spec v x auth group u
    obtain ⟨t,finish,leg,ext,eq,steps,stored⟩ := ih layout valid
    simp only [List.map_cons,run,List.sum_cons,List.length_cons,frames]
    exact ⟨t,finish,leg,grow.trans ext,eq.trans same,by omega,by omega⟩

end BeeKEMVariants.Dynamic.Directory.Depot
