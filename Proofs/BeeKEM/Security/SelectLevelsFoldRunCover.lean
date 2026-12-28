module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

variable {V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive.Ordinal (issued_le)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}

variable {bad : User m → Nat → Prop}

theorem outside_iff (run : Replay.RealLog q hh k t) :
    ((chart q bad).policy.atLog t).OutsideWallet t.log k ↔
      ∀ b, ∀ r ∈ forbidden q k t b, bad b r := by
  rw [Turns.outside_iff run.log]
  constructor
  · intro ok b r mem
    obtain ⟨ban,existsRow⟩ := mem_inter.mp mem
    exact of_not_not fun no ↦ disjoint_left.mp (ok b)
      ((read_iff run).mpr ⟨existsRow,no⟩) ban
  intro ok b
  refine disjoint_left.mpr fun r mem ban ↦ ?_
  obtain ⟨existsRow,no⟩ := (read_iff run).mp mem
  exact no (ok b r (mem_inter.mpr ⟨ban,existsRow⟩))

theorem sub_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Neighborhood.Sub (required hh i t).leaves ((chart q bad).policy.atLog t) ↔
      ∀ b, ∀ r ∈ want hh i t b, ¬bad b r := by
  constructor
  · intro sub b r mem
    rcases mem_demand.mp mem with ⟨on,rfl⟩|⟨j,on,rot,rfl⟩
    · exact initial.mp (sub.1 b on)
    exact (selected run rot).mp (sub.2 j on)
  intro ok
  refine ⟨fun b on ↦ initial.mpr (ok b 0 (mem_demand.mpr (.inl ⟨on,rfl⟩))),?_⟩
  intro j on
  obtain ⟨b,rot⟩ := SharedRows.issued run hit.2.2 (j := j) (of_decide_eq_true on)
  exact (selected run rot).mpr (ok b _ (mem_demand.mpr (.inr ⟨j,on,rot,rfl⟩)))

theorem cover_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Covers ((chart q bad).policy.atLog t) hh k i t ↔
      (∀ b, ∀ r ∈ want hh i t b, ¬bad b r) ∧ ∀ b, ∀ r ∈ forbidden q k t b, bad b r := by
  rw [Covers,outside_iff run,sub_iff run hit,and_comm]

def price (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  cost (want hh i t) (forbidden q k t)

theorem exact_price (R : Nat) (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (∃ C : Word m q R, Covers ((chart q (denies C)).policy.atLog t) hh k i t) ↔
      Online.Cuts.Full hh k i t ∧ price hh k i t ≤ R := by
  rw [full_iff run hit,price,← optimal (R := R) (roof_le run hit)]
  exact exists_congr fun _ ↦ cover_iff run hit

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
