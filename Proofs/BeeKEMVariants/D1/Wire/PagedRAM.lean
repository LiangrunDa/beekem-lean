module

public import Proofs.BeeKEMVariants.D1.Wire.PagedCache

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {α : Type} {i j M : ℕ}

structure RAM (α : Type) where
  heads : ℕ
  used : ℕ
  header : ℕ → ℕ × ℕ
  data : ℕ → Bin α

namespace RAM

def start (h : ℕ → ℕ × ℕ) (d : ℕ → Bin α) : RAM α := ⟨0,0,h,d⟩

def read (M : ℕ) (r : RAM α) (i o : ℕ) : Codec.Meter (Option α) :=
  if i < r.heads then
    let t := r.header i
    let j := slot M t.2 o
    if j < width t.2 then
      let b := r.data (t.1+j)
      ⟨Bin.read o b,32⟩
    else ⟨none,18⟩
  else ⟨none,4⟩

theorem read_cost (M : ℕ) (r : RAM α) (i o : ℕ) :
    (read M r i o).ticks ≤ 32 := by
  dsimp only [read]
  split_ifs <;> simp

def write (bs : Bins α) (base : ℕ) (raw : ℕ → Bin α) :
    ℕ → Codec.Meter (ℕ → Bin α)
  | 0 => ⟨raw,2⟩
  | n+1 =>
    let t := write bs base raw n
    let x := cell bs n
    ⟨Function.update t.val (base+n) x,t.ticks+10⟩

theorem write_cost (bs : Bins α) (base : ℕ) (raw : ℕ → Bin α) (n : ℕ) :
    (write bs base raw n).ticks = 10*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [write]; dsimp only; omega

theorem outside (bs : Bins α) (base : ℕ) (raw : ℕ → Bin α) (n : ℕ)
    (other : i < base ∨ base+n ≤ i) : (write bs base raw n).val i = raw i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [write]
    dsimp only
    rw [Function.update_of_ne (show i ≠ base+n by omega)]
    exact ih (by omega)

theorem inside (bs : Bins α) (base : ℕ) (raw : ℕ → Bin α) (n : ℕ) (lt : j < n) :
    (write bs base raw n).val (base+j) = cell bs j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [write]
    dsimp only
    by_cases eq : j = n
    · subst j
      rw [Function.update_self]
    rw [Function.update_of_ne (show base+j ≠ base+n by omega)]
    exact ih (by omega)

def attach (M : ℕ) (r : RAM α) (xs : List (ℕ × α)) : Codec.Meter (RAM α) :=
  let p := make M xs
  let t := write p.val.rows r.used r.data p.val.rows.size
  let h := Function.update r.header r.heads (r.used,p.val.count)
  ⟨⟨r.heads+1,r.used+p.val.rows.size,h,t.val⟩,p.ticks+t.ticks+15⟩

theorem attach_cost (M : ℕ) (r : RAM α) (xs : List (ℕ × α)) :
    let a := attach M r xs
    a.val.heads = r.heads+1 ∧ a.val.used = r.used+(2*xs.length+3) ∧
      a.ticks = 80*xs.length+84 := by
  simp only [attach,write_cost,(make_cost ..).2.1,(make_cost ..).2.2,true_and]
  omega

theorem keep (M : ℕ) (r : RAM α) (xs : List (ℕ × α)) (hi : i < r.heads)
    (hj : j < r.used) :
    let a := (attach M r xs).val
    a.header i = r.header i ∧ a.data j = r.data j := by
  exact ⟨Function.update_of_ne hi.ne ..,outside _ _ _ _ (.inl hj)⟩

theorem fresh_memory (M : ℕ) (r : RAM α) (xs : List (ℕ × α))
    (hi : r.heads < i) (hj : r.used+(2*xs.length+3) ≤ j) :
    let a := (attach M r xs).val
    a.header i = r.header i ∧ a.data j = r.data j := by
  refine ⟨Function.update_of_ne hi.ne' ..,outside _ _ _ _ (.inr ?_)⟩
  rw [(make_cost ..).2.1]; exact hj

end RAM

end BeeKEMVariants.Dynamic.D1Wire.Paged
