module

public import Proofs.BeeKEMVariants.D1.Wire.PagedBill

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

namespace Gate
open Proofs.BeeKEM.Variants.C1.Head

variable {M i j : ℕ} {world : Finset ℕ} {name : ℕ → LocalName.Name (Fin M)}
    {m : ℕ → Patch Word Word} {is : List ℕ} {s : Directory.Archive M Unit}
variable {x : Fin M} {b : ℕ} {key : Code Word} {f : Codec.Field key}
    {vs : List (File M)} {auth : Meta.Auth M} {group : Word}

structure Boot (M : ℕ) where
  people : Directory.Memory
  folders : ℕ → Directory.Heap
  cell : Directory.Handle → Option (Directory.Record M Unit)
  tags : Directory.Handle → ℕ
  header : ℕ → ℕ × ℕ
  raw : ℕ → Bin (Packet Word Word)

def blank (M : ℕ) : Boot M :=
  let c : Directory.Memory := ⟨fun _ ↦ #[],fun _ ↦ ⟨0,.leaf 0,.leaf 0⟩⟩
  ⟨c,fun _ ↦ .empty c,fun _ ↦ none,fun _ ↦ 0,fun _ ↦ (0,0),fun _ ↦ .blank⟩

def Boot.begin (boot : Boot M) :=
  start (Directory.Depot.empty boot.people boot.folders boot.cell)
    boot.tags boot.header boot.raw

theorem Boot.ready (boot : Boot M) :
    Ready world name m [] (Directory.Archive.empty M Unit) boot.begin :=
  initial (Directory.Depot.initial ..) ..

structure Checked (world : Finset ℕ) (name : ℕ → LocalName.Name (Fin M))
    (m : ℕ → Patch Word Word) (is : List ℕ) (x : Fin M) (vs : List (File M))
    (r : Intake M) : Prop where
  online : ∃ s, Ready world name m is s r.state
  checks : r.checks = vs.length
  pages : r.state.ram.heads = is.toFinset.card
  bins : r.state.ram.used = 2*volume ((first is).map m)+3*is.toFinset.card
  billed : ∀ extra, r.ticks + extra*volume ((first is).map m) ≤ (8179+2*extra)*bits x vs+1

theorem check (boot : Boot M) (unique : Set.InjOn name ↑world)
    (matches' : Matches world name m vs is) (prep : Prepared x f b vs)
    (width : Fits x vs) (yes : Confirmed x auth group vs) :
    Checked world name m is x vs (input x f b auth group boot.begin (encoded x vs)) := by
  obtain ⟨same,num,elapsed⟩ := input_spec boot.begin prep yes
  obtain ⟨last,done,price⟩ := run boot.ready unique matches' x
  have bound := total x matches' width []
  rw [List.nil_append] at done price bound
  rw [show allocation m [] = 0 by rfl] at price bound
  obtain ⟨heads,bytes⟩ := catalog_size M m is
  refine ⟨⟨last,same.symm ▸ done⟩,num,?_,?_,?_⟩
  · rw [same,done.ram.heads,heads]
  · rw [same,done.ram.used,bytes]
  intro extra
  have control := fee_bound x vs
  have vol : volume ((first is).map m) ≤ 2*bits x vs := by
    rw [allocation] at bound
    omega
  have add := Nat.mul_le_mul_left extra vol
  rw [← Nat.mul_assoc,Nat.mul_comm extra 2] at add
  rw [Nat.add_mul]
  omega

end Gate

end BeeKEMVariants.Dynamic.D1Wire.Paged
