module

public import Proofs.BeeKEMVariants.D1.Machine.Tape

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

variable {α : Type} (u : ℕ → α)

@[simp] theorem pull_stop (a n : ℕ) : (pull u a n).stop = a+n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [pull]; dsimp only; rw [ih]; omega

@[simp] theorem pull_cost (a n : ℕ) : (pull u a n).ticks = 4*n+1 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [pull]; dsimp only; rw [ih]; omega

@[simp] theorem optional_stop (a n : ℕ) (live : Bool) :
    (optional u a n live).stop = a+live.toNat*n := by
  cases live <;> simp [optional]

@[simp] theorem optional_cost (a n : ℕ) (live : Bool) :
    (optional u a n live).ticks = 4*(live.toNat*n)+1 := by
  cases live <;> simp [optional]

@[simp] theorem triple_stop (a n i : ℕ) :
    (triple u a n i).stop = a+3*n := by
  simp only [triple,pull_stop]
  omega

@[simp] theorem triple_cost (a n i : ℕ) :
    (triple u a n i).ticks = 4*(3*n)+9 := by
  simp only [triple,pull_cost]
  omega

@[simp] theorem scan_stop (n a : ℕ) (is : List ℕ) :
    (scan u n a is).stop = a+3*is.length*n := by
  induction is generalizing a with
  | nil => simp [scan]
  | cons i is ih =>
    simp only [scan,triple_stop,ih,List.length_cons]
    ring

@[simp] theorem scan_cost (n a : ℕ) (is : List ℕ) :
    (scan u n a is).ticks = 4*(3*is.length*n)+14*is.length+1 := by
  induction is generalizing a with
  | nil => simp [scan]
  | cons i is ih =>
    simp only [scan,triple_cost,ih,List.length_cons]
    ring

@[simp] theorem scan_ids (n a : ℕ) (is : List ℕ) :
    (scan u n a is).value.map Triple.id = is := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [scan,List.map_cons,ih]
    rfl

@[simp] theorem readAt_stop (n b : ℕ) (live : Bool) (is : List ℕ) (a : ℕ) :
    (readAt n b live is u a).stop = a+length n b live is := by
  simp only [readAt,optional_stop,scan_stop,length]
  ring

@[simp] theorem readAt_cost (n b : ℕ) (live : Bool) (is : List ℕ) (a : ℕ) :
    (readAt n b live is u a).ticks = 4*length n b live is+14*is.length+16 := by
  simp only [readAt,optional_cost,scan_cost,length]
  ring

theorem split_cost (n b : ℕ) (live : Bool) (is : List ℕ) (u : ℕ → Bool) :
    let r := split n b live is u
    r.stop = length n b live is ∧ r.ticks = 4*r.stop+14*is.length+16 ∧
      r.value.rows.map Triple.id = is := by
  dsimp only [split]
  rw [readAt_stop,readAt_cost,Nat.zero_add]
  exact ⟨rfl,rfl,scan_ids ..⟩

end BeeKEMVariants.Dynamic.D1Tape
