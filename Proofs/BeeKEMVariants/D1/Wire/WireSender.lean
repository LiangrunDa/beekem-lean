module

public import Proofs.BeeKEMVariants.D1.Wire.WirePublic

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire

open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret PPT Heap Birth Controller Stage

variable {M b n : ℕ} {α β : Type}

structure Counts where
  pairs : ℕ
  shares : ℕ
  xors : ℕ
  sessions : ℕ
  deriving DecidableEq

def Counts.plus (x y : Counts) : Counts :=
  ⟨x.pairs + y.pairs,x.shares + y.shares,x.xors + y.xors,x.sessions + y.sessions⟩

def calls (a : ℕ) (live : Bool) : Counts :=
  ⟨3*a + 2*live.toNat,2*a + live.toNat,2*a + live.toNat,live.toNat⟩

structure Work (α : Type) where
  value : α
  cost : Counts

def done (x : α) : Work α := ⟨x,⟨0,0,0,0⟩⟩

def next (x : Work α) (f : α → Work β) : Work β :=
  let y := f x.value
  ⟨y.value,x.cost.plus y.cost⟩

structure Coins (n b : ℕ) where
  own : Bits n
  key : ℕ → Bits n
  temp : ℕ → Bool → Bits n
  last : Bits n
  word : Bits b

variable (C : Local) (z : ℕ) (tape : Coins n b)

def keyPair (s : Bits n) : Work (Word × Word) :=
  ⟨Open.pair C z s,⟨1,0,0,0⟩⟩

def encapsulate (temp : Word × Word) (pk plain : Word) : Work Open.Box :=
  ⟨Open.makeBox C z temp pk plain,⟨0,1,1,0⟩⟩

def boxOf (s : Bits n) (pk plain : Word) :=
  next (keyPair C z s) fun temp ↦ encapsulate C z temp pk plain

def sample (v : Bits b) : Work Word :=
  ⟨List.ofFn v,⟨0,0,0,1⟩⟩

def personal (live : Bool) :=
  if live then keyPair C z tape.own else done ([],[])

abbrev Keys := ℕ → Word × Word

def keys : List ℕ → Work Keys
  | [] => done fun _ ↦ ([],[])
  | i::is => next (keyPair C z (tape.key i)) fun a ↦
      next (keys is) fun tail ↦ done (Function.update tail i a)

theorem keys_hit (is : List ℕ) {i : ℕ} (h : i ∈ is) :
    (keys C z tape is).value i = Open.pair C z (tape.key i) := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    change Function.update (keys C z tape is).value j (Open.pair C z (tape.key j)) i = _
    rcases List.mem_cons.mp h with eq | mem
    · subst i
      exact Function.update_self ..
    by_cases e : i = j
    · subst i
      exact Function.update_self ..
    rw [Function.update_of_ne e,ih mem]

theorem keys_cost (is : List ℕ) :
    (keys C z tape is).cost = ⟨is.length,0,0,0⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [keys,next,keyPair,done,ih,Counts.plus,List.length_cons]
    simp [Nat.add_comm]

def rows (M : ℕ) (pairs : Keys) (pub : ℕ → Word) : List ℕ → Work (Patch Word Word)
  | [] => done []
  | i::is =>
    let a := pairs i
    next (boxOf C z (tape.temp i false) (pub (side i false)) a.2) fun l ↦
    next (boxOf C z (tape.temp i true) (pub (side i true)) a.2) fun r ↦
    next (rows M pairs pub is) fun xs ↦
    done ((M-i,parentPacket a.1 l r)::xs)

theorem rows_cost (pairs : Keys) (pub : ℕ → Word) (is : List ℕ) :
    (rows C z tape M pairs pub is).cost = ⟨2*is.length,2*is.length,2*is.length,0⟩ := by
  induction is with
  | nil => simp [rows,done]
  | cons i is ih =>
    simp only [rows,next,boxOf,keyPair,encapsulate,done,ih,Counts.plus,List.length_cons]
    congr 1 <;> omega

def finish (M : ℕ) (live : Bool) (pub : ℕ → Word) (own : Word)
    (xs : Patch Word Word) : Work (Patch Word Word) :=
  if live then
    next (sample tape.word) fun v ↦
    next (boxOf C z tape.last (pub 1) v) fun top ↦
    done ((M,sessionPacket top)::(xs ++ [(0,memberPacket own)]))
  else done xs

def send (v : Stage.Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (live : Bool) : Work (Patch Word Word) :=
  let is := v.dirty.sort (· ≤ ·)
  next (personal C z tape live) fun own ↦
  next (keys C z tape is) fun pairs ↦
  let pub := destination v rank past old own.1 (fun i ↦ (pairs i).1)
  next (rows C z tape M pairs pub is) fun xs ↦ finish C z tape M live pub own.1 xs

theorem send_cost (v : Stage.Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (live : Bool) :
    (send C z tape v rank past old live).cost = calls v.dirty.card live := by
  cases live <;>
    simp only [send,next,personal,keys_cost,rows_cost,finish,boxOf,keyPair,encapsulate,done,
      sample,Counts.plus,Finset.length_sort,calls,Bool.toNat_true,Bool.toNat_false,
      Bool.false_eq_true,ite_false,ite_true] <;>
    congr 1 <;> omega

def Counts.randomBits (u : Counts) (n b : ℕ) := u.pairs * n + u.sessions * b

theorem send_randomBits (v : Stage.Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (live : Bool) :
    (send C z tape v rank past old live).cost.randomBits n b =
      (3*v.dirty.card + 2*live.toNat)*n + live.toNat*b := by
  rw [send_cost]
  rfl

end BeeKEMVariants.Dynamic.D1Wire
