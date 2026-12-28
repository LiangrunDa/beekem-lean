module

public import Proofs.BeeKEMVariants.D1.Index.RangeProbe

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Program

open Expr Index

def Lane.number : Lane → Nat
  | .logs => 0
  | .owner => 1
  | .starts => 2
  | .masks => 3
  | .mins => 4
  | .tab => 5

def Lane.ofNumber : Nat → Lane
  | 0 => .logs
  | 1 => .owner
  | 2 => .starts
  | 3 => .masks
  | 4 => .mins
  | _ => .tab

def address (f : Lane) (j : Nat) : Nat := 6 * j + f.number

variable {s : Index} {x j m w : Nat}

theorem address_lt (f : Lane) (h : j < m) : address f j < 6 * m := by
  have : f.number < 6 := by cases f <;> decide
  unfold address
  omega

theorem address_row (f : Lane) (j : Nat) : address f j / 6 = j := by
  have : f.number < 6 := by cases f <;> decide
  unfold address
  omega

theorem address_lane (f : Lane) (j : Nat) : Lane.ofNumber (address f j % 6) = f := by
  have : f.number < 6 := by cases f <;> decide
  have eq : address f j % 6 = f.number := by unfold address; omega
  rw [eq]
  cases f <;> rfl

theorem address_unique {f g : Lane} {i j : Nat} (eq : address f i = address g j) :
    i = j ∧ f = g := by
  constructor
  · exact (address_row f i).symm.trans ((congrArg (· / 6) eq).trans (address_row g j))
  · exact (address_lane f i).symm.trans
      ((congrArg (fun a ↦ Lane.ofNumber (a % 6)) eq).trans (address_lane g j))

def Capacity (m w : Nat) : Prop := 6 * m ≤ 2^w ∧ 3 ≤ w

theorem Capacity.of_size (size : 4 * (m + 2) ≤ 2^w) (space : 6 * m ≤ 2^w) :
    Capacity m w := by
  refine ⟨space, ?_⟩
  by_contra short
  have small : 2^w ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem Capacity.data (h : Capacity m w) : bound m < 2^w := by
  have bits : 2^3 ≤ 2^w := Nat.pow_le_pow_right (by decide) h.2
  unfold Capacity at h
  unfold bound
  omega

theorem Capacity.addr (h : Capacity m w) (f : Lane) (hj : j < m) : address f j < 2^w := by
  have := address_lt f hj
  unfold Capacity at h
  omega

theorem Capacity.parts (h : Capacity m w) (f : Lane) (hj : j < m) :
    2 < w ∧ 4*j < 2^w ∧ 2*j < 2^w ∧ 6*j < 2^w ∧ f.number < 2^w := by
  have hit := h.addr f hj
  unfold address at hit
  have := h.2
  omega

theorem Capacity.shift (h : Capacity m w) (pow : 2^j ≤ bound m) : j < w :=
  Nat.lt_of_not_ge fun ge ↦ (pow.trans_lt h.data).not_ge (Nat.pow_le_pow_right (by decide) ge)

theorem Capacity.le (h : Capacity m w) {n : Nat} (le : n ≤ m) : Capacity n w := by
  unfold Capacity at *
  omega

structure Packed (m w : Nat) where
  n : Fin (2^w)
  b : Fin (2^w)
  r : Fin (2^w)
  ram : Fin (6*m) → Fin (2^w)

def encode (built : Built s) (cap : Capacity s.n w) : Packed s.n w :=
  let mem := (stored built).memory built (Nat.le_refl _)
  let lim : s.n < 2^w := (show s.n ≤ bound s.n by unfold bound; omega).trans_lt cap.data
  ⟨⟨s.n, lim⟩, ⟨s.b, mem.head.trans_lt lim⟩, ⟨s.r, mem.off.trans_lt lim⟩,
    fun i ↦ ⟨Lane.view s (Lane.ofNumber (i.val % 6)) (i.val / 6),
      (mem.words _ _).trans_lt cap.data⟩⟩

def Packed.bank (a : Packed m w) (f : Lane) : Bank := fun j ↦
  if hj : j < m then (a.ram ⟨address f j, address_lt f hj⟩).val else 0

def Packed.decode (a : Packed m w) : Index :=
  ⟨a.n.val, a.b.val, a.r.val, a.bank .logs, a.bank .owner, a.bank .starts,
    a.bank .masks, a.bank .mins, a.bank .tab⟩

theorem encode_bank (built : Built s) (cap : Capacity s.n w) (f : Lane) :
    (encode built cap).bank f = Lane.view s f := by
  funext i
  unfold Packed.bank
  split
  · simp only [encode, address_row, address_lane]
  · exact ((stored built f).1 _ (by omega)).symm

theorem decode_encode (built : Built s) (cap : Capacity s.n w) :
    (encode built cap).decode = s := by
  simp only [Packed.decode, encode_bank]
  rfl

namespace Expr

inductive Visit (s : Index) (x : Nat) {α : Kind} (e : Expr α) : {β : Kind} → Expr β → Prop
  | root : Visit s x e e
  | half {a} (prev : Visit s x e (.half a)) : Visit s x e a
  | pow {a} (prev : Visit s x e (.pow a)) : Visit s x e a
  | peek {f a} (prev : Visit s x e (.peek f a)) : Visit s x e a
  | left {β : Kind} {o : Op β} {a b} (prev : Visit s x e (.op o a b)) : Visit s x e a
  | right {β : Kind} {o : Op β} {a b} (prev : Visit s x e (.op o a b)) : Visit s x e b
  | cond {β : Kind} {a b : Expr β} {c} (prev : Visit s x e (.branch c a b)) : Visit s x e c
  | thenArm {β : Kind} {a b : Expr β} {c} (prev : Visit s x e (.branch c a b))
      (yesCase : eval s x c = true) : Visit s x e a
  | elseArm {β : Kind} {a b : Expr β} {c} (prev : Visit s x e (.branch c a b))
      (noCase : eval s x c ≠ true) : Visit s x e b

variable {α β : Kind} {e : Expr α} {v : Expr β}

theorem Visit.safe (path : Visit s x e v) (h : Safe s x m e) : Safe s x m v := by
  induction path with
  | root => exact h
  | half _ ih => exact ih
  | pow _ ih | peek _ ih | left _ ih | cond _ ih => exact ih.1
  | right _ ih => exact ih.2.1
  | thenArm _ yesCase ih => exact ih.2.1 yesCase
  | elseArm _ noCase ih => exact ih.2.2 noCase

theorem Visit.word (mem : Memory s m) (cap : Capacity m w) (input : x < 2^w)
    {a : Expr .word} (path : Visit s x e a) (h : Safe s x m e) : eval s x a < 2^w := by
  have lim := cap.data
  have out : (eval s x a : Nat) ≤ 2^w - 1 :=
    (path.safe h).within mem (by omega) (by omega)
  exact Nat.lt_of_le_of_lt out (by omega)

theorem Visit.load (cap : Capacity m w) {f : Lane} {a : Expr .word}
    (path : Visit s x e (.peek f a)) (h : Safe s x m e) :
    address f (eval s x a) < 6*m ∧ address f (eval s x a) < 2^w :=
  ⟨address_lt f (path.safe h).2, cap.addr f (path.safe h).2⟩

theorem Visit.shift (cap : Capacity m w) {a : Expr .word}
    (path : Visit s x e (.pow a)) (h : Safe s x m e) : eval s x a < w :=
  cap.shift (path.safe h).2

theorem Visit.bit (cap : Capacity m w) {a z : Expr .word}
    (path : Visit s x e (.op .bit a z)) (h : Safe s x m e) : eval s x z < w :=
  cap.shift (path.safe h).2.2

end Expr

theorem Write.Safe.address_bounds {a : Write} (h : a.Safe s x m)
    (cap : Capacity m w) (en : eval s x a.enable = true) (f : Lane) :
    address f (eval s x a.addr) < 6*m ∧ address f (eval s x a.addr) < 2^w :=
  ⟨address_lt f (h.2 en).2.1, cap.addr f (h.2 en).2.1⟩

end Proofs.BeeKEM.Variants.C1.Range.Program
