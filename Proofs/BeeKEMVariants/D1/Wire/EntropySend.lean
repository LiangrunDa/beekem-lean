module

public import Proofs.BeeKEMVariants.D1.Wire.EntropyLaw

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Entropy

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage Finset
open scoped BigOperators

variable {M n b : ℕ} {d : Finset ℕ} {live : Bool}

def fullCoins (x : Block M n b) : Coins n b where
  own := (x 0).1
  key i := (x (offset M i)).1
  temp i r := ((x (offset M i)).2.2 r).1
  last := ((x (Fin.last M)).2.2 false).1
  word := (x (Fin.last M)).2.1

def single (h : live) : Fin live.toNat := ⟨0,by rw [h]; decide⟩

def sparseCoins (s : Sparse d live n b) : Coins n b where
  own := if h : live then s.1 (.inl (single h)) else fun _ ↦ false
  key i := if h : i ∈ d then s.1 (.inr (.inl (⟨i,h⟩,none))) else fun _ ↦ false
  temp i r := if h : i ∈ d then s.1 (.inr (.inl (⟨i,h⟩,some r))) else fun _ ↦ false
  last := if h : live then s.1 (.inr (.inr (single h))) else fun _ ↦ false
  word := if h : live then s.2 (single h) else fun _ ↦ false

structure Agree (d : Finset ℕ) (live : Bool) (x y : Coins n b) : Prop where
  own : live → x.own = y.own
  key : ∀ i ∈ d, x.key i = y.key i
  temp : ∀ i ∈ d, ∀ r, x.temp i r = y.temp i r
  last : live → x.last = y.last
  word : live → x.word = y.word

theorem agree (d : Finset ℕ) (live : Bool) (x : Block M n b) :
    Agree d live (sparseCoins (project d live x)) (fullCoins x) where
  own h := by simp only [sparseCoins,dite_eq_left h]; rfl
  key i h := by simp only [sparseCoins,dite_eq_left h]; rfl
  temp i h r := by simp only [sparseCoins,dite_eq_left h]; rfl
  last h := by simp only [sparseCoins,dite_eq_left h]; rfl
  word h := by simp only [sparseCoins,dite_eq_left h]; rfl

structure Result (b : ℕ) where
  patch : Patch Word Word
  own : Option (Word × Word)
  word : Option (Bits b)

variable (C : Local) (z : ℕ)

def complete (t : Coins n b) (M : ℕ) (live : Bool) (pub : ℕ → Word) (own : Word × Word)
    (xs : Patch Word Word) : Work (Result b) :=
  let out := finish C z t M live pub own.1 xs
  ⟨⟨out.value,if live then some own else none,if live then some t.word else none⟩,out.cost⟩

def produce (t : Coins n b) (v : Stage.Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (live : Bool) : Work (Result b) :=
  let is := v.dirty.sort (· ≤ ·)
  next (personal C z t live) fun own ↦
  next (keys C z t is) fun pairs ↦
  let pub := destination v rank past old own.1 (fun i ↦ (pairs i).1)
  next (rows C z t M pairs pub is) fun xs ↦ complete C z t M live pub own xs

def wire (out : Work (Result b)) : Work (Patch Word Word) := ⟨out.value.patch,out.cost⟩

theorem wire_produce (t : Coins n b) (v : Stage.Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (live : Bool) :
    wire (produce C z t v rank past old live) = send C z t v rank past old live := rfl

variable {x y : Coins n b}

theorem keys_eq (ok : Agree d live x y) (is : List ℕ) (sub : ∀ i ∈ is, i ∈ d) :
    keys C z x is = keys C z y is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [keys,keys,ok.key i (sub _ (List.mem_cons_self ..)),
      ih (fun _ h ↦ sub _ (List.mem_cons_of_mem _ h))]

theorem rows_eq (ok : Agree d live x y) (M : ℕ) (pairs : Keys) (pub : ℕ → Word)
    (is : List ℕ) (sub : ∀ i ∈ is, i ∈ d) :
    rows C z x M pairs pub is = rows C z y M pairs pub is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have eq := ok.temp i (sub _ (List.mem_cons_self ..))
    simp only [rows,eq,ih (fun _ h ↦ sub _ (List.mem_cons_of_mem _ h))]

theorem complete_eq (ok : Agree d live x y) (M : ℕ) (pub : ℕ → Word) (own : Word × Word)
    (xs : Patch Word Word) :
    complete C z x M live pub own xs = complete C z y M live pub own xs := by
  by_cases l : live
  · simp only [complete,finish,ite_eq_left l,ok.last l,ok.word l]
  simp only [complete,finish,ite_eq_right l]

theorem produce_eq (v : Stage.Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (ok : Agree v.dirty live x y) :
    produce C z x v rank past old live = produce C z y v rank past old live := by
  have first : personal C z x live = personal C z y live := by
    by_cases l : live
    · simp [personal,l,ok.own l]
    simp [personal,l]
  have sub : ∀ i ∈ v.dirty.sort (· ≤ ·), i ∈ v.dirty :=
    fun _ m ↦ (Finset.mem_sort _).mp m
  simp only [produce,first,keys_eq C z ok _ sub,rows_eq C z ok _ _ _ _ sub,complete_eq C z ok]

variable (h : Variants.C1.History (Fin M)) (old : ℕ → Patch Word Word)
    (a : Variants.C1.Event (Fin M))

def full (x : Block M n b) : Work (Result b) :=
  produce C z (fullCoins x) (Recover.layout (h.publish a) h.rank) h.rank
    (h.inbox a.author) old a.row.isSome

def sparse (s : Sparse (dirty h a) a.row.isSome n b) : Work (Result b) :=
  produce C z (sparseCoins s) (Recover.layout (h.publish a) h.rank) h.rank
    (h.inbox a.author) old a.row.isSome

theorem sparse_project (x : Block M n b) :
    sparse C z h old a (project (dirty h a) a.row.isSome x) = full C z h old a x :=
  produce_eq C z _ _ _ _ (agree _ _ x)

theorem full_mean (shape : ∀ i ∈ dirty h a, 0 < i ∧ i < M) (f : Work (Result b) → ℝ) :
    (𝔼 x : Block M n b, f (full C z h old a x)) =
      𝔼 s : Sparse (dirty h a) a.row.isSome n b, f (sparse C z h old a s) := by
  rw [← project_mean _ _ shape (fun s ↦ f (sparse C z h old a s))]
  simp_rw [sparse_project]

theorem sparse_cost (s : Sparse (dirty h a) a.row.isSome n b) :
    (sparse C z h old a s).cost = calls (dirty h a).card a.row.isSome :=
  send_cost C z _ _ _ _ _ _

end BeeKEMVariants.Dynamic.D1Wire.Entropy
