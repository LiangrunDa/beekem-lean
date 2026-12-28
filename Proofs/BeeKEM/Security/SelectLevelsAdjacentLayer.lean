module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentPair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (Graded forced level want)
open Strata (above below debt)
open Exposure (fee)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {c u : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {A B : Seed m q h}

def anchor (m q : Nat) (d : Fin (h+1)) : Seed m q h :=
  (fun _ ↦ decide (0 < d.val),fun _ ↦ d)

def lower (m q : Nat) (l : Fin h) := anchor m q l.castSucc
def upper (m q : Nat) (l : Fin h) := anchor m q l.succ

theorem compatible (m q : Nat) (l : Fin h) :
    Compatible (lower m q l) (upper m q l) := by
  intro f
  constructor
  · intro j deep x
    simp only [splice,lower,upper,anchor,Fin.val_castSucc,Fin.val_succ] at deep ⊢
    split <;> split at deep <;> apply decide_eq_true <;>
      simp only [Fin.val_succ,Fin.val_castSucc] at deep <;> omega
  intro j i _
  simp only [splice,lower,upper,anchor]
  split <;> split <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> omega

def base (d : Nat) : Coord m q → Nat
  | .inl _ => (decide (0 < d)).toNat
  | .inr _ => d

theorem steps (d : Nat) (c : Coord m q) :
    base d c ≤ base (d+1) c ∧ base (d+1) c ≤ base d c + 1 := by
  cases c with
  | inl b =>
    simp only [base,decide_eq_true (Nat.succ_pos _),Bool.toNat_true]
    exact ⟨LeafChoice.bit_bound _,Nat.succ_pos _⟩
  | inr j => exact ⟨Nat.le_succ _,le_rfl⟩

def high (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  (touched i t.log).filter fun c ↦ base d c < level (required hh i t) c

def low (h k : Nat) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  (touched i t.log).filter fun c ↦ level (Evidence.byLog q h k t).optimal c < base d c

theorem want_anchor (m q : Nat) (l : Fin (h+1)) (c : Coord m q) :
    want (anchor m q l) c = base l.val c := by cases c <;> rfl

theorem forced_anchor (hh : 0 < h) (l : Fin (h+1)) :
    forced hh k i t (anchor m q l) = high hh i t l.val ∪ low h k i t l.val := by
  ext c
  simp only [forced,high,low,mem_union,mem_filter,want_anchor,and_or_left]

theorem high_sub (hh : 0 < h) (d : Nat) :
    high hh i t (d+1) ⊆ high hh i t d := by
  intro c mem
  obtain ⟨seen,gt⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨seen,(steps d c).1.trans_lt gt⟩

theorem low_sub (h k d : Nat) : low h k i t d ⊆ low h k i t (d+1) := by
  intro c mem
  obtain ⟨seen,lt⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨seen,lt.trans_le (steps d c).1⟩

theorem disjoint (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h) (d : Nat) :
    Disjoint (high hh i t d) (low h k i t (d+1)) := by
  refine disjoint_left.mpr fun c yes no ↦ ?_
  have le := Retention.level_le (Retention.upper (Retention.mandatory hh top)) c
  have lo := (mem_filter.mp yes).2
  have hi := (mem_filter.mp no).2
  have step := (steps d c).2
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
