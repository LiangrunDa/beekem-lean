module

public import Proofs.BeeKEMVariants.D1.Wire.EngineValue
public import Proofs.BeeKEMVariants.D1.Paths.TraverseLocal

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

abbrev Ref (Q : ℕ) := Fin Q × ℕ
abbrev Bank (Q : ℕ) := Ref Q → Hint

variable {Q M : ℕ} {x y : Fin Q} {i j : ℕ}

def Resident (bank : Bank Q) (e : ℕ → Fin Q) (M : ℕ)
    (messages : ℕ → Patch Word Word) (s : View) :=
  ∀ j ∈ s, ∀ o ≤ M, ∀ p, (messages j).lookup o = some p →
    bank (e j,o) = p.recipient

abbrev Memory := Array (Array Hint)

def view (ram : Memory) : Bank Q :=
  fun ref ↦ (ram[ref.1.val]?.bind (fun row ↦ row[ref.2]?)).join

def Space (ram : Memory) (Q M : ℕ) : Prop :=
  ∀ x : Fin Q, ∃ row, ram[x.val]? = some row ∧ M < row.size

def empty (Q M : ℕ) : Memory := Array.replicate Q (Array.replicate (M+1) none)

theorem space_empty (Q M : ℕ) : Space (empty Q M) Q M := by
  intro x
  exact ⟨Array.replicate (M+1) none,by simp [empty,x.isLt],by simp⟩

def save (x : Fin Q) (i : ℕ) (v : Hint) (ram : Memory) : Memory :=
  ram.modify x.val fun row ↦ row.setIfInBounds i v

theorem save_space {ram : Memory} (h : Space ram Q M) (x : Fin Q) (i : ℕ) (v : Hint) :
    Space (save x i v ram) Q M := by
  intro y
  obtain ⟨row,atY,lim⟩ := h y
  rw [save,Array.getElem?_modify,atY]
  split
  · exact ⟨_,rfl,by simpa using lim⟩
  exact ⟨_,rfl,lim⟩

theorem save_read {ram : Memory} (h : Space ram Q M) (x : Fin Q) {i : ℕ} (hi : i ≤ M)
    (v : Hint) : view (save x i v ram) (x,i) = v := by
  obtain ⟨row,atX,lim⟩ := h x
  simp [save,view,Array.getElem?_modify,atX,hi.trans_lt lim]

theorem save_other (ram : Memory) (x : Fin Q) (i : ℕ) (v : Hint) (y : Fin Q) (j : ℕ)
    (diff : x ≠ y ∨ i ≠ j) : view (save x i v ram) (y,j) = view ram (y,j) := by
  by_cases eq : x = y
  · subst y
    have ne := diff.resolve_left (not_not.mpr rfl)
    simp only [save,view,Array.getElem?_modify,ite_true]
    cases ram[x.val]? <;> simp [ne]
  have ne : x.val ≠ y.val := fun he ↦ eq (Fin.ext he)
  simp [save,view,Array.getElem?_modify,ne]

def install (x : Fin Q) (ram : Memory) : Patch Word Word → Codec.Meter Memory
  | [] => ⟨ram,1⟩
  | (o,p)::ps =>
    let t := install x ram ps
    ⟨save x o p.recipient t.val,t.ticks+16⟩

theorem install_ticks (x : Fin Q) (ram : Memory) (ps : Patch Word Word) :
    (install x ram ps).ticks = 16*ps.length+1 := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨i,p⟩
    simp only [install,ih,List.length_cons]
    omega

theorem install_space {ram : Memory} (h : Space ram Q M) (x : Fin Q) (ps : Patch Word Word) :
    Space (install x ram ps).val Q M := by
  induction ps with
  | nil => exact h
  | cons r rs ih =>
    rcases r with ⟨i,p⟩
    exact save_space ih _ _ _

theorem install_other (ram : Memory) (ne : x ≠ y) (ps : Patch Word Word) (j : ℕ) :
    view (install x ram ps).val (y,j) = view ram (y,j) := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨i,p⟩
    exact (save_other _ _ _ _ _ _ (.inl ne)).trans ih

theorem install_hit {ram : Memory} (h : Space ram Q M) (x : Fin Q) (ps : Patch Word Word)
    (hi : i ≤ M) {p : Packet Word Word} (found : ps.lookup i = some p) :
    view (install x ram ps).val (x,i) = p.recipient := by
  induction ps with
  | nil => contradiction
  | cons r rs ih =>
    rcases r with ⟨k,u⟩
    by_cases same : i=k
    · subst k
      simp only [List.lookup_cons,beq_self_eq_true,Option.some.injEq] at found
      subst u
      exact save_read (install_space h x rs) x hi _
    rw [List.lookup_cons,beq_eq_false_iff_ne.mpr same] at found
    exact (save_other _ x k _ x i (.inr (Ne.symm same))).trans (ih found)

end BeeKEMVariants.Dynamic.D1Wire.Engine
