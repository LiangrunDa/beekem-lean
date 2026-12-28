module

public import Proofs.BeeKEMVariants.D1.Machine.TapeSequence

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

def source (d : Finset ℕ) (live : Bool) (n b : ℕ) (u : ℕ → Bool) : Sparse d live n b :=
  (flatten d live n b).symm (fun j ↦ u j.val)

def coins (d : Finset ℕ) (live : Bool) (n b : ℕ) (u : ℕ → Bool) : Coins n b :=
  sparseCoins (source d live n b u)

theorem read_seed (u : ℕ → Bool) (i : SeedIx d live) (j : Fin n) :
    (source d live n b u).1 i j = u (j.val + n * (order d live i).val) := rfl

theorem read_session (u : ℕ → Bool) (i : Fin live.toNat) (j : Fin b) :
    (source d live n b u).2 i j =
      u ((3*d.card+2*live.toNat)*n + (j.val+b*i.val)) := rfl

theorem order_own (i : Fin live.toNat) : (order d live (.inl i)).val = i.val := rfl

theorem order_parent (i : d) (r : Option Bool) :
    (order d live (.inr (.inl (i,r)))).val =
      live.toNat+((direction r).val+3*(d.sort (· ≤ ·)).idxOf i.val) := rfl

theorem order_last (i : Fin live.toNat) :
    (order d live (.inr (.inr i))).val = live.toNat+(d.card*3+i.val) := rfl

theorem own_at (d : Finset ℕ) (n b : ℕ) (u : ℕ → Bool) (j : Fin n) :
    (coins d true n b u).own j = u j.val := by
  change (source d true n b u).1 (.inl ⟨0,by decide⟩) j = _
  simp only [read_seed,order_own,Nat.mul_zero,Nat.add_zero]

theorem last_at (d : Finset ℕ) (n b : ℕ) (u : ℕ → Bool) (j : Fin n) :
    (coins d true n b u).last j = u (n+3*d.card*n+j.val) := by
  change (source d true n b u).1 (.inr (.inr ⟨0,by decide⟩)) j = _
  rw [read_seed,order_last]
  congr 1
  simp only [Bool.toNat_true]
  ring

theorem word_at (d : Finset ℕ) (n b : ℕ) (u : ℕ → Bool) (j : Fin b) :
    (coins d true n b u).word j = u (n+3*d.card*n+n+j.val) := by
  change (source d true n b u).2 ⟨0,by decide⟩ j = _
  rw [read_session]
  congr 1
  simp only [Bool.toNat_true]
  ring

def first (d : Finset ℕ) (live : Bool) (n i : ℕ) :=
  live.toNat*n + 3*(d.sort (· ≤ ·)).idxOf i*n

theorem key_at {i : ℕ} (hi : i ∈ d) (live : Bool) (n b : ℕ) (u : ℕ → Bool) (j : Fin n) :
    (coins d live n b u).key i j = u (first d live n i+j.val) := by
  simp only [coins,sparseCoins,dite_eq_left hi,read_seed,order_parent,first]
  rw [show (direction none).val = 0 by rfl]
  congr 1
  ring

theorem left_at {i : ℕ} (hi : i ∈ d) (live : Bool) (n b : ℕ) (u : ℕ → Bool) (j : Fin n) :
    (coins d live n b u).temp i false j = u (first d live n i+n+j.val) := by
  simp only [coins,sparseCoins,dite_eq_left hi,read_seed,order_parent,first]
  rw [show (direction (some false)).val = 1 by rfl]
  congr 1
  ring

theorem right_at {i : ℕ} (hi : i ∈ d) (live : Bool) (n b : ℕ) (u : ℕ → Bool) (j : Fin n) :
    (coins d live n b u).temp i true j = u (first d live n i+n+n+j.val) := by
  simp only [coins,sparseCoins,dite_eq_left hi,read_seed,order_parent,first]
  rw [show (direction (some true)).val = 2 by rfl]
  congr 1
  ring

theorem inactive (d : Finset ℕ) (n b : ℕ) (u : ℕ → Bool) :
    let t := coins d false n b u
    t.own = (fun _ ↦ false) ∧ t.last = (fun _ ↦ false) ∧ t.word = (fun _ ↦ false) :=
  ⟨rfl,rfl,rfl⟩

theorem outside {i : ℕ} (hi : i ∉ d) (live : Bool) (n b : ℕ) (u : ℕ → Bool) :
    let t := coins d live n b u
    t.key i = (fun _ ↦ false) ∧ ∀ r, t.temp i r = (fun _ ↦ false) := by
  simp [coins,sparseCoins,hi]

end BeeKEMVariants.Dynamic.D1Tape
