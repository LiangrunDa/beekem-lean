module

public import Proofs.BeeKEMVariants.D1.Machine.TapeCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

variable {α : Type} (u : ℕ → α)

theorem pull_range (a n : ℕ) :
    (pull u a n).value = (List.range' a n).map u := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [pull,List.range'_succ,List.map_cons,ih]

theorem optional_range (a n : ℕ) (live : Bool) :
    (optional u a n live).value = (List.range' a (live.toNat*n)).map u := by
  cases live <;> simp [optional,pull_range]

theorem triple_range (a n i : ℕ) :
    (triple u a n i).value.bits = (List.range' a (3*n)).map u := by
  simp only [triple,Triple.bits,pull_stop,pull_range,←List.map_append,
    List.range'_append_1,Nat.add_assoc]
  rw [show 3*n = n+(n+n) by omega]

theorem scan_range (n a : ℕ) (is : List ℕ) :
    ((scan u n a is).value.flatMap Triple.bits) =
      (List.range' a (3*is.length*n)).map u := by
  induction is generalizing a with
  | nil => simp [scan]
  | cons i is ih =>
    simp only [scan,List.flatMap_cons,triple_range,triple_stop,ih,
      ← List.map_append,List.range'_append_1,List.length_cons]
    rw [show 3*(is.length+1)*n = 3*n+3*is.length*n by ring]

theorem readAt_range (n b : ℕ) (live : Bool) (is : List ℕ) (a : ℕ) :
    (readAt n b live is u a).value.bits =
      (List.range' a (length n b live is)).map u := by
  simp only [readAt,Bundle.bits,optional_stop,scan_stop,optional_range,scan_range,
    ←List.map_append,List.range'_append_1,Nat.add_assoc,length]
  congr 2
  ring

theorem addresses (n b : ℕ) (live : Bool) (is : List ℕ) (a : ℕ) :
    (readAt n b live is id a).value.bits = List.range' a (length n b live is) := by
  rw [readAt_range,List.map_id]

theorem payload (n b : ℕ) (live : Bool) (is : List ℕ) (u : ℕ → Bool) :
    let r := split n b live is u
    r.value.bits = (List.range r.stop).map u ∧ r.value.bits.length = r.stop := by
  simp [split,readAt_range,List.range'_eq_map_range]

theorem pull_value (a n : ℕ) :
    (pull u a n).value = List.ofFn (fun i : Fin n ↦ u (a+i.val)) := by
  induction n generalizing a with
  | zero => simp [pull]
  | succ n ih =>
    rw [pull,List.ofFn_succ]
    dsimp only
    rw [ih]
    congr 2
    funext i
    congr 1
    rw [Fin.val_succ]
    omega

end BeeKEMVariants.Dynamic.D1Tape
