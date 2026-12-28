module

public import Proofs.BeeKEM.Security.CommonPackStrong

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

abbrev Size (m q B : Nat) := B * 2^(m+1+(q+1))

def group (r : Fin (Size m q B)) : Fin B :=
  (finProdFinEquiv.symm r : Fin B × Fin (2^(m+1+(q+1)))).1

def code (r : Fin (Size m q B)) : Coord m q → Bool :=
  Search.coordBits m q (finProdFinEquiv.symm r : Fin B × Fin (2^(m+1+(q+1)))).2

def index (i : Fin B) (bits : Coord m q → Bool) : Fin (Size m q B) :=
  finProdFinEquiv (i,(Search.coordBits m q).symm bits)

theorem group_index (i : Fin B) (a : Coord m q → Bool) : group (index i a) = i := by
  simp only [index,group,Equiv.symm_apply_apply]

theorem code_index (i : Fin B) (a : Coord m q → Bool) : code (index i a) = a := by
  simp only [index,code,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def unpack (a : Coord m q → Bool) : Mask m q := ⟨fun u ↦ a (.inl u), fun s ↦ a (.inr s)⟩

def mask (r : Fin (Size m q B)) : Mask m q := unpack (code r)

structure Policy (P : Suite) (m q h B : Nat) where
  pos : 0 < B
  slice : Slice m q
  causal : Causal slice
  use : Access m
  initial : Fin B → (u : User m) → ({a : User m // a < u} → P.PK) → Bool
  read : Fin B → (s : Slot q) → (User m → P.PK) →
    ({i : Slot q // i < s} → Fin h → P.PK) → List (Query (User m)) → Bool

namespace Policy

variable (D : Policy P m q h B) (T : Table P m q h)

def first (i : Fin B) (u : User m) : Bool :=
  D.initial i u (fun a ↦ T (init a.val))

def row (i : Fin B) (s : Slot q) (xs : List (Query (User m))) : Bool :=
  D.read i s (fun u ↦ T (init u)) (fun a l ↦ T (focus a.val l)) (D.slice s xs)

def online : Online m q B where
  initial := D.first T
  read i s xs := D.read i s (fun u ↦ T (init u)) (fun a l ↦ T (focus a.val l)) xs

def plan : RowPlan m q B := (D.online T).planWith D.slice

def label (i : Fin B) (t : Transcript (User m)) : Fin (Size m q B) :=
  index i (Sum.elim (D.first T i) (fun s ↦ D.row T i s t.log))

theorem group_label (i : Fin B) (t : Transcript (User m)) :
    group (D.label T i t) = i := group_index ..

theorem mask_label (i : Fin B) (t : Transcript (User m)) :
    mask (D.label T i t) = (D.plan T).selected i t := by
  rw [mask,label,code_index]
  rfl

def design (k : Nat) : Design m q k (Size m q B) 1 where
  ok := ((D.plan T).earliest D.pos k D.use).ok
  choose t r := decide (r = D.label T ((D.plan T).first D.pos k D.use t) t)
  mask := mask
  count t _ _ := by
    let r := D.label T ((D.plan T).first D.pos k D.use t) t
    rw [show (Finset.univ.filter fun i ↦ decide (i = r)) = {r} by ext; simp,
      Finset.card_singleton]

theorem ok (k : Nat) (t : Transcript (User m)) :
    (D.design T k).ok t = true ↔ ∃ i, ValidMask D.use k t ((D.plan T).selected i t) :=
  (D.plan T).earliest_iff D.pos k D.use t

end Policy

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
