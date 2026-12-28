module

public import Proofs.BeeKEM.Security.SelectLevelsFilterNeed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

variable {i j : Slot q} {t : Transcript (User m)} {M : Mask q}

theorem slot {e : Nat} (pos : 0 < e) (le : e ≤ i.val+1) :
    (Target.slot q (e-1)).val+1 = e ∧ Target.slot q (e-1) ≤ i := by
  have small : e-1 ≤ i.val := by omega
  have eq : (Target.slot q (e-1)).val = e-1 :=
    min_eq_left (small.trans (Nat.le_of_lt_succ i.isLt))
  exact ⟨by omega,show (Target.slot q (e-1)).val ≤ i.val from eq.le.trans small⟩

theorem skipped (x : User m) (le : j ≤ i) :
    skip (⟨i,M⟩ : Choice m q) x (j.val+1) ↔ j ∈ M := by
  have eq : Target.slot q (j.val+1-1) = j :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  change (j.val+1 ≤ i.val+1 ∧ Target.slot q (j.val+1-1) ∈ M) ↔ _
  rw [eq,and_iff_right (Nat.succ_le_succ le)]

theorem protect_iff :
    Protects (⟨i,M⟩ : Choice m q) t.dag t.log (i.val+1) ↔ bar i t ⊆ M := by
  constructor
  · intro ok j mem
    obtain ⟨x,eq⟩ := mem_bar.mp mem
    exact (skipped x (earlier mem)).mp (ok x _ (Nat.zero_lt_succ _) eq.symm)
  intro all x e pos eq
  obtain ⟨same,le⟩ := slot (i := i) pos (eq.le.trans Reserve.tip_le)
  have ins : Target.slot q (e-1) ∈ bar i t := mem_bar.mpr ⟨x,eq.symm.trans same.symm⟩
  exact same ▸ (skipped x le).mpr (all ins)

theorem cover_iff (log : Timing.Actual t.dag t.log) :
    Covers (⟨i,M⟩ : Choice m q) k t ↔ Disjoint (need k i t) M := by
  constructor
  · intro ok
    apply disjoint_left.mpr
    intro j mem off
    obtain ⟨le,x,s,leak,seen,up,kept⟩ := mem_need.mp mem
    exact ok x s leak _ seen up kept ((skipped x le).mpr off)
  intro ok x s leak e seen up kept skip
  change e ≤ i.val+1 ∧ Target.slot q (e-1) ∈ M at skip
  obtain ⟨same,le⟩ := slot (i := i) (log.positive _ _ leak _ seen) skip.1
  apply disjoint_left.mp ok _ skip.2
  rw [mem_need]
  exact ⟨le,x,s,leak,by rw [same]; exact ⟨seen,up,kept⟩⟩

theorem fits_iff (log : Timing.Actual t.dag t.log) :
    Fits k i t M ↔ Protects (⟨i,M⟩ : Choice m q) t.dag t.log (i.val+1) ∧
      Covers (⟨i,M⟩ : Choice m q) k t := by
  rw [protect_iff,cover_iff log,Fits]

def price (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (bar i t) (need k i t)

theorem can {L : Nat} (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (small : price k i t ≤ L) : ∃ M ∈ Separator.list q L, Fits k i t M := by
  obtain ⟨M,mem,first,free⟩ := Separator.all q L _ _ (separate log hit) small
  exact ⟨M,mem,first,free.symm⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
