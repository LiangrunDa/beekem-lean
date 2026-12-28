module

public import Proofs.BeeKEMVariants.D1.Wire.PagedService
public import Proofs.BeeKEMVariants.D1.Index.DirectoryReceive
public import Proofs.BeeKEMVariants.D1.Index.DirectoryBulk

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

namespace Gate
open Proofs.BeeKEM.Variants.C1.Head

variable {M i j : ℕ} {world : Finset ℕ} {name : ℕ → LocalName.Name (Fin M)}
    {m : ℕ → Patch Word Word} {is : List ℕ} {s : Directory.Archive M Unit}

abbrev File (M : ℕ) := Meta.Frame (Fin M) × Patch Word Word

structure State (M : ℕ) where
  dirs : Directory.Depot M Unit
  tags : Directory.Handle → ℕ
  ram : PublicRAM

def step (st : State M) (v : File M) : Codec.Meter (State M) :=
  let p := st.dirs.process v.1
  match (Meta.cachePacket v.1).id with
  | .inl _ =>
    let recv := st.ram.receive M (!p.added) v.2
    let tags := if p.added then Function.update st.tags p.slot st.ram.heads else st.tags
    ⟨⟨p.state,tags,recv.val⟩,p.frames+recv.ticks+14⟩
  | .inr _ => ⟨⟨p.state,st.tags,st.ram⟩,p.frames+6⟩

def route (st : State M) : List (File M) → Codec.Meter (State M)
  | [] => ⟨st,1⟩
  | v::vs =>
    let a := step st v
    let t := route a.val vs
    ⟨t.val,a.ticks+t.ticks+6⟩

structure Ready (world : Finset ℕ) (name : ℕ → LocalName.Name (Fin M))
    (m : ℕ → Patch Word Word) (is : List ℕ)
    (s : Directory.Archive M Unit) (st : State M) : Prop where
  valid : s.Valid
  refines : Directory.Depot.Layout s st.dirs
  ram : Layout (catalog M m is) st.ram
  absent : ∀ i ∈ world, s.read (.inl (name i)) = none ↔ i ∉ is
  tags : ∀ i ∈ world, i ∈ is → ∃ h, s.book.resolve (.inl (name i)) = some h ∧
    st.tags h = (first is).idxOf i

variable {st : State M} {v : File M}

def start (dirs : Directory.Depot M Unit) (tags : Directory.Handle → ℕ)
    (header : ℕ → ℕ × ℕ) (raw : ℕ → Bin (Packet Word Word)) : State M :=
  ⟨dirs,tags,RAM.start header raw⟩

theorem initial {dirs : Directory.Depot M Unit}
    (empty : Directory.Depot.Layout (Directory.Archive.empty M Unit) dirs)
    (tags : Directory.Handle → ℕ) (header : ℕ → ℕ × ℕ) (raw : ℕ → Bin (Packet Word Word)) :
    Ready world name m [] (Directory.Archive.empty M Unit) (start dirs tags header raw) := by
  refine ⟨Directory.Archive.valid_empty ..,empty,initial_ram ..,?_,?_⟩
  · intro i _
    exact iff_of_true rfl (by simp)
  intro i _ h
  contradiction

theorem absent_step (ok : s.Valid) (f : Meta.Frame (Fin M)) (p : Directory.Id M) :
    (Directory.Wire.process s f).state.read p = none ↔
      p ≠ (Meta.cachePacket f).id ∧ s.read p = none := by
  have extra := (Directory.Wire.identify_spec ok (Directory.Wire.who f)).1
  have h := (Directory.Archive.register_spec extra.valid (Meta.cachePacket f)).miss extra.valid p
  rw [extra.read_eq ok] at h
  exact h

theorem seen (ok : Ready world name m is s st) (jmem : j ∈ world)
    (hit : (Meta.cachePacket v.1).id = .inl (name j)) :
    (!(st.dirs.process v.1).added) = decide (j ∈ is) := by
  have p := Directory.Wire.process_spec ok.valid v.1
  have eq := p.added
  rw [hit,ok.absent j jmem] at eq
  rw [(Directory.Depot.process_eq ok.refines ok.valid _).added]
  by_cases found : j ∈ is
  · have not := Bool.eq_false_iff.mpr (fun h ↦ eq.mp h found)
    simp [not,found]
  simp [eq.mpr found,found]

theorem retained (ok : Ready world name m is s st) (old : i ∈ is) (inside : i ∈ world)
    (v : File M) (j : ℕ) :
    ∃ h, (Directory.Wire.process s v.1).state.book.resolve (.inl (name i)) = some h ∧
      (if (st.dirs.process v.1).added then
          Function.update st.tags (st.dirs.process v.1).slot st.ram.heads
        else st.tags) h = (first (is++[j])).idxOf i := by
  obtain ⟨h,slot,num⟩ := ok.tags i inside old
  have p := Directory.Wire.process_spec ok.valid v.1
  have dp := Directory.Depot.process_eq ok.refines ok.valid v.1
  have cell := p.grows.address slot
  have hit : i ∈ first is := by simpa [first] using old
  have eq : (first (is++[j])).idxOf i = (first is).idxOf i := by
    rw [first_step]
    split
    · rfl
    simp [List.idxOf_append,hit]
  refine ⟨h,cell,?_⟩
  rw [dp.added,dp.slot,eq]
  split
  · rename_i fresh
    have diff : h ≠ (Directory.Wire.process s v.1).slot := by
      intro same
      have key := p.valid.book.resolve_unique (cell.trans (congrArg some same)) p.packet
      have missing := p.added.mp fresh
      rw [← key] at missing
      exact (ok.absent i inside).mp missing old
    rw [Function.update_of_ne diff]
    exact num
  exact num

end Gate

end BeeKEMVariants.Dynamic.D1Wire.Paged
