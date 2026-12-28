module

public import Proofs.BeeKEM.Security.SelectLevelsTraceActual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links

variable {k k' : Nat} {t : Transcript (User m)}

variable {i : Slot q} {hh : 0 < h} {F G : Mask m q} {s : View} {r : Nat}

def cutoff (s : View) : WithTop Nat :=
  if pos : s.Nonempty then ↑(s.min' pos) else ⊤

theorem le_cutoff : (k : WithTop Nat) ≤ cutoff s ↔ ∀ r ∈ s, k ≤ r := by
  rw [cutoff]
  split
  · rename_i pos
    refine WithTop.coe_le_coe.trans ?_
    exact ⟨fun le _ mem ↦ le.trans (min'_le _ _ mem),fun all ↦ all _ (min'_mem _ _)⟩
  rename_i empty
  exact ⟨fun _ _ mem ↦ (empty ⟨_,mem⟩).elim,fun _ ↦ le_top⟩

theorem cutoff_le (mem : r ∈ s) : cutoff s ≤ (r : WithTop Nat) := by
  rw [cutoff,dite_eq_left (show s.Nonempty from ⟨_,mem⟩)]
  exact WithTop.coe_le_coe.mpr (min'_le _ _ mem)

theorem cutoff_eq : cutoff s = (r : WithTop Nat) ↔ r ∈ s ∧ ∀ b ∈ s, r ≤ b := by
  refine ⟨fun eq ↦ ⟨?_,le_cutoff.mp eq.ge⟩,fun ⟨mem,lo⟩ ↦
    le_antisymm (cutoff_le mem) (le_cutoff.mpr lo)⟩
  unfold cutoff at eq
  split at eq
  · rename_i pos
    have e : s.min' pos = r := WithTop.coe_injective eq
    rw [← e]
    exact min'_mem _ _
  exact ((WithTop.coe_ne_top (a := r)) eq.symm).elim

def expiry (F : Mask m q) (t : Transcript (User m)) :=
  cutoff (Scan.walletLimits F t.log)

theorem outside_iff : F.OutsideWallet t.log k ↔ (k : WithTop Nat) ≤ expiry F t := by
  rw [expiry,le_cutoff,Scan.limits_iff]

theorem expiry_mono (le : Neighborhood.Sub F G) (t : Transcript (User m)) :
    expiry G t ≤ expiry F t := by
  have down : ∀ k : Nat, (k : WithTop Nat) ≤ expiry G t → (k : WithTop Nat) ≤ expiry F t :=
    fun _ ok ↦ outside_iff.mp ((outside_iff.mpr ok).down le.1 le.2)
  cases a : expiry F t with
  | top => exact le_top
  | coe r =>
    by_contra! lt
    have ok : ((r+1 : Nat) : WithTop Nat) ≤ expiry G t := by
      cases b : expiry G t with
      | top => exact le_top
      | coe b' =>
        rw [b,WithTop.coe_lt_coe] at lt
        exact WithTop.coe_le_coe.mpr lt
    have le' := down _ ok
    rw [a] at le'
    exact (Nat.not_succ_le_self r) (WithTop.coe_le_coe.mp le')

theorem expiry_witness (eq : expiry F t = (r : WithTop Nat)) :
    r ≤ t.log.length ∧ F.OutsideWallet t.log r ∧
      ∃ x s, Query.compromise x s ∈ t.log ∧ r ∈ Scan.walletLimitsAt F t.log x s := by
  obtain ⟨mem,all⟩ := cutoff_eq.mp eq
  exact ⟨Scan.limit_bound mem,Scan.limits_iff.mpr all,Scan.mem_walletLimits.mp mem⟩

def ceiling (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  expiry (required hh i t).leaves t

theorem entire_le (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    expiry (Profile.entire m q) t ≤ ceiling hh i t :=
  expiry_mono ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩ _

theorem full_iff_le (hh : 0 < h) :
    (Evidence.byLog q h k t).optimal.keep i = h ↔
      Feasible h i t ∧ (k : WithTop Nat) ≤ ceiling hh i t := by
  rw [full_iff hh,outside_iff,ceiling]

theorem denied_iff (hh : 0 < h) :
    Replay.Mixed.Denied q h k i t ↔ Screen.Accept k i.val t ∧
      (¬ Feasible h i t ∨ ceiling hh i t < (k : WithTop Nat)) := by
  rw [Replay.Mixed.Denied,lt_iff_le_and_ne,and_iff_right (Evidence.optimal_le _ _),
    ne_eq,full_iff_le hh,not_and_or,not_le]
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
