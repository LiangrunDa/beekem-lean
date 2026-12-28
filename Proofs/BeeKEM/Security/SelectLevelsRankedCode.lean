module

public import Proofs.BeeKEM.Security.SelectLevelsRankedList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

structure Code (m q h : Nat) where
  initial : User m → Bool
  rank : Slot q → Equiv.Perm (Fin (h+1))

namespace Code

variable (c : Code m q h) (i : Slot q) (t : Transcript (User m)) (M : Profile m q)

def base : Seed m q h := (c.initial,fun j ↦ (c.rank j).symm 0)

def decode (v : Coord m q → Bool) (y : Word q h) : Seed m q h :=
  (fun u ↦ if v (.inl u) then !(c.initial u) else c.initial u,
    fun j ↦ (c.rank j).symm (y j))

def index (j : Slot q) : Fin (h+1) :=
  c.rank j ⟨min (M.keep j) h,Nat.lt_succ_of_le (min_le_right _ _)⟩

def cost := bill (touched i t.log).toRight (c.index M)

def codeword (j : Slot q) : Fin (h+1) :=
  if j ∈ (touched i t.log).toRight then c.index M j else 0

theorem index_eq (cap : ∀ j, M.keep j ≤ h) (j : Slot q) :
    c.index M j = c.rank j ⟨M.keep j,Nat.lt_succ_of_le (cap j)⟩ := by
  simp [index,min_eq_left (cap j)]

theorem zero (cap : ∀ j, M.keep j ≤ h) (j : Slot q) :
    c.index M j = 0 ↔ (c.base.2 j).val = M.keep j := by
  rw [c.index_eq M cap j,← Equiv.eq_symm_apply]
  exact ⟨fun e ↦ (congrArg Fin.val e).symm,fun e ↦ Fin.ext e.symm⟩

theorem exact_charge : charge (c.codeword i t M) = c.cost i t M := by
  rw [← bill_eq (s := (touched i t.log).toRight) (by
    intro j hj; simp [codeword,hj])]
  exact prod_congr rfl fun j hj ↦ by simp [codeword,hj]

theorem outside (cap : ∀ j, M.keep j ≤ h) (j : Slot q)
    (off : j ∉ (edits i t c.base M).toRight) : c.codeword i t M j = 0 := by
  unfold codeword
  split
  next mem =>
    apply (c.zero M cap j).mpr
    by_contra ne
    exact off (mem_toRight.mpr (mem_filter.mpr ⟨mem_toRight.mp mem,decide_eq_true ne⟩))
  rfl

theorem agrees (cap : ∀ j, M.keep j ≤ h) {v : Coord m q → Bool}
    (eq : CoveringArray.Agrees (touched i t.log) (different c.base M) v) :
    Agrees (touched i t.log) M (c.decode v (c.codeword i t M)) := by
  constructor
  · intro u mem
    cases x : c.initial u <;> cases z : M.initial u <;>
      simp [decode,eq (.inl u) (mem_toLeft.mp mem),different,base,x,z]
  intro j mem
  simp [decode,codeword,mem_toRight.mp mem,c.index_eq M cap]

theorem cost_eq {r : Seed m q h} (eq : Agrees (touched i t.log) M r) :
    c.cost i t (encode i r) = c.cost i t M := by
  unfold cost bill
  apply prod_congr rfl
  intro j hj
  have seen := mem_toRight.mp hj
  simp only [index,eq.keep (before (t := t) seen) seen]

theorem affordable (v : Coord m q → Bool) (y : Word q h) :
    c.cost i t (encode i (c.decode v y)) ≤ charge y := by
  refine le_trans (b := bill (touched i t.log).toRight y) (le_of_eq ?_) bill_le
  unfold cost bill
  apply prod_congr rfl
  intro j hj
  have lt := before (t := t) (mem_toRight.mp hj)
  have cap := Mixed.cap i (c.decode v y)
  rw [c.index_eq _ cap]
  simp [encode,decode,lt,lt.ne]

end Code

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
