module

public import Proofs.BeeKEMVariants.D1.Wire.PagedBin

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {α : Type} {M p i j : ℕ} {d : Finset ℕ} {xs : List (ℕ × α)}

abbrev Bins (α : Type) := Array (Bin α)

def cell (bs : Bins α) (i : ℕ) : Bin α := bs[i]?.getD .blank

theorem modify {bs : Bins α} (h : i < bs.size) (v : ℕ × α) (j : ℕ) :
    cell (bs.modify i (Bin.add v)) j =
      if i = j then Bin.add v (cell bs j) else cell bs j := by
  rw [cell,Array.getElem?_modify]
  by_cases eq : i = j
  · subst i
    simp [cell,h]
  simp [cell,eq]

theorem initial (p i : ℕ) :
    cell (Array.replicate (width p) (.blank : Bin α)) i = .blank := by
  rw [cell,Array.getElem?_replicate]
  split <;> rfl

def Fits (M p : ℕ) (d : Finset ℕ) (bs : Bins α) :=
  ∀ i, Bin.Fits (fun x ↦ Key M d x ∧ slot M p x = i) (cell bs i)

theorem fits_step {bs : Bins α} {v : ℕ × α}
    (ok : Fits M p d bs) (legal : Key M d v.1) (h : slot M p v.1 < bs.size) :
    Fits M p d (bs.modify (slot M p v.1) (Bin.add v)) := by
  intro i
  rw [modify h]
  split
  · exact Bin.fits (ok _) ⟨legal,by assumption⟩
  exact ok _

theorem read_step {bs : Bins α} {v : ℕ × α}
    (ok : Fits M p d bs) (legal : Key M d v.1) (h : slot M p v.1 < bs.size)
    (shape : Shape d) (count : d.card ≤ p) (o : ℕ) :
    Bin.read o (cell (bs.modify (slot M p v.1) (Bin.add v)) (slot M p o)) =
      if o=v.1 then some v.2 else Bin.read o (cell bs (slot M p o)) := by
  rw [modify h]
  split
  · exact Bin.step (ok _) ⟨legal,by assumption⟩ (two shape count _) _
  rename_i ne
  rw [ite_eq_right (show o ≠ v.1 from fun e ↦ ne (congrArg (slot M p) e.symm))]

def scan (M p : ℕ) : List (ℕ × α) → Codec.Meter (Bins α)
  | [] => ⟨Array.replicate (width p) .blank,8*width p+4⟩
  | v::vs =>
    let t := scan M p vs
    let idx := slot M p v.1
    ⟨t.val.modify idx (Bin.add v),t.ticks+40⟩

theorem scan_size (M p : ℕ) (xs : List (ℕ × α)) :
    (scan M p xs).val.size = width p ∧
      (scan M p xs).ticks = 8*width p+4+40*xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons v vs ih =>
    simp only [scan,Array.size_modify,ih.1,ih.2,List.length_cons,true_and]
    omega

theorem scan_spec (shape : Shape d) (count : d.card ≤ p)
    (valid : ∀ v ∈ xs, Key M d v.1) :
    Fits M p d (scan M p xs).val ∧
      ∀ o, Bin.read o (cell (scan M p xs).val (slot M p o)) = xs.lookup o := by
  induction xs with
  | nil =>
    constructor
    · intro i
      rw [scan]; dsimp only; rw [initial]; trivial
    intro o
    rw [scan]; dsimp only; rw [initial]; rfl
  | cons v vs ih =>
    obtain ⟨ok,rd⟩ := ih (fun y m ↦ valid y (List.mem_cons_of_mem _ m))
    have legal := valid v List.mem_cons_self
    have h := (bounded shape count legal).trans_eq (scan_size M p vs).1.symm
    refine ⟨fits_step ok legal h,?_⟩
    intro o
    rw [scan]
    dsimp only
    rw [read_step ok legal h shape count,rd]
    rcases v with ⟨i,x⟩
    rw [List.lookup_cons]
    by_cases same : o=i <;> simp [same]
    rw [show (o == i) = false from beq_eq_false_iff_ne.mpr same]

end BeeKEMVariants.Dynamic.D1Wire.Paged
