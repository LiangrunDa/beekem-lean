module

public import Proofs.BeeKEM.Security.SelectLevelsReserveScore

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

abbrev Mask (q : Nat) := Finset (Slot q)

structure Choice (m q : Nat) where
  cut : Slot q
  kept : Mask q

instance maskPolicy : Policy (User m) (Choice m q) where
  skip d _ e := e ≤ d.cut.val+1 ∧ Target.slot q (e-1) ∈ d.kept
  dec _ _ _ := inferInstance

def want (t : Transcript (User m)) (k : Nat) (j : Slot q) : Query (User m) → Bool
  | .compromise x s =>
    decide (j.val+1 ∈ s ∧ (x,j.val+1) ∈ Scan.updates t.log ∧
      Scan.issuedAfter t.log s x (j.val+1) < k)
  | _ => false

def need (k : Nat) (i : Slot q) (t : Transcript (User m)) : Mask q :=
  univ.filter (fun j ↦ j ≤ i ∧ t.log.any (want t k j))

def bar (i : Slot q) (t : Transcript (User m)) : Mask q :=
  univ.filter (fun j ↦ ∃ x : User m, Reserve.read t.dag (i.val+1) x t.log = j.val+1)

def Fits (k : Nat) (i : Slot q) (t : Transcript (User m)) (M : Mask q) :=
  bar i t ⊆ M ∧ Disjoint (need k i t) M

variable {i j : Slot q} {t : Transcript (User m)} {M : Mask q}

theorem mem_need :
    j ∈ need k i t ↔ j ≤ i ∧ ∃ x s, Query.compromise x s ∈ t.log ∧ j.val+1 ∈ s ∧
      Query.update x (j.val+1) ∈ t.log ∧ Scan.issuedAfter t.log s x (j.val+1) < k := by
  rw [need,mem_filter,and_iff_right (mem_univ _),List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u,mem,ok⟩
    cases u <;> simp only [want,decide_eq_true_eq,Scan.mem_updates] at ok
    all_goals first | contradiction | exact ⟨_,_,mem,ok⟩
  rintro ⟨x,s,leak,yes⟩
  exact ⟨_,leak,decide_eq_true ⟨yes.1,Scan.mem_updates.mpr yes.2.1,yes.2.2⟩⟩

theorem mem_bar : j ∈ bar i t ↔ ∃ x, tip t.dag t.log (i.val+1) x = j.val+1 := by
  simp only [bar,mem_filter,mem_univ,true_and,Reserve.read_eq]

theorem earlier (mem : j ∈ bar i t) : j ≤ i := by
  obtain ⟨x,eq⟩ := mem_bar.mp mem
  have le := Reserve.tip_le (g := t.dag) (qs := t.log) (c := i.val+1) (x := x)
  rw [eq] at le
  exact Nat.le_of_succ_le_succ le

theorem separate (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    Disjoint (bar i t) (need k i t) := by
  apply disjoint_left.mpr
  intro j a b
  obtain ⟨x,eq⟩ := mem_bar.mp a
  obtain ⟨_,y,s,leak,seen,up,kept⟩ := mem_need.mp b
  have issued := Reserve.tip_mem (show 0 < tip t.dag t.log (i.val+1) x by omega)
  rw [eq] at issued
  obtain rfl := log.unique _ (Nat.zero_lt_succ _) _ _ issued.2 up
  exact Reserve.away log hit.1.1 hit.2.1 leak seen up kept eq.symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
