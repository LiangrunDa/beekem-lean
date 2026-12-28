module

public import Proofs.BeeKEMVariants.D1.Wire.PagedSlot

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {α : Type} {S : ℕ → Prop} {v : ℕ × α}

inductive Bin (α : Type)
  | blank
  | one (x : ℕ × α)
  | pair (x y : ℕ × α)

namespace Bin

def add (v : ℕ × α) : Bin α → Bin α
  | .blank => .one v
  | .one x => if x.1 = v.1 then .one v else .pair x v
  | .pair x y => if x.1 = v.1 then .pair v y else .pair x v

def read (o : ℕ) : Bin α → Option α
  | .blank => none
  | .one x => if o=x.1 then some x.2 else none
  | .pair x y => if o=x.1 then some x.2 else if o=y.1 then some y.2 else none

def Fits (S : ℕ → Prop) : Bin α → Prop
  | .blank => True
  | .one x => S x.1
  | .pair x y => S x.1 ∧ S y.1

theorem fits {b : Bin α} (ok : Fits S b) (fresh : S v.1) : Fits S (add v b) := by
  cases b with
  | blank => exact fresh
  | one x => rw [add]; split; exact fresh; exact ⟨ok,fresh⟩
  | pair x y => rw [add]; split; exact ⟨fresh,ok.2⟩; exact ⟨ok.1,fresh⟩

theorem step {b : Bin α} (ok : Fits S b) (fresh : S v.1) (two : Two S) (o : ℕ) :
    read o (add v b) = if o = v.1 then some v.2 else read o b := by
  cases b with
  | blank => rfl
  | one x =>
    rw [add]
    split <;> simp only [read] <;> split_ifs <;> first | rfl | omega
  | pair x y =>
    have h := two ok.1 ok.2 fresh
    rw [add]
    split <;> simp only [read] <;> split_ifs <;> first | rfl | omega

end Bin

end BeeKEMVariants.Dynamic.D1Wire.Paged
