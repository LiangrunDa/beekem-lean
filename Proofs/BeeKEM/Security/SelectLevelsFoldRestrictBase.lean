module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

def restrictMask (M N : Mask m q) : Mask m q where
  initial b := M.initial b && N.initial b
  row j := M.row j && N.row j

def restrictPolicy (F G : Policy m q) : Policy m q where
  initial b := F.initial b && G.initial b
  rows t j := F.rows t j && G.rows t j
  past j t u eq := by rw [F.past j t u eq,G.past j t u eq]

theorem atLog (F G : Policy m q) (t : Transcript (User m)) :
    (restrictPolicy F G).atLog t = restrictMask (F.atLog t) (G.atLog t) := rfl

theorem subset_iff (X M N : Mask m q) :
    Neighborhood.Sub X (restrictMask M N) ↔ Neighborhood.Sub X M ∧ Neighborhood.Sub X N := by
  simp only [Neighborhood.Sub,restrictMask,Bool.and_eq_true]
  exact ⟨fun ⟨a,b⟩ ↦ ⟨⟨fun x h ↦ (a x h).1,fun j h ↦ (b j h).1⟩,
    ⟨fun x h ↦ (a x h).2,fun j h ↦ (b j h).2⟩⟩,
    fun ⟨a,b⟩ ↦ ⟨fun x h ↦ ⟨a.1 x h,b.1 x h⟩,fun j h ↦ ⟨a.2 j h,b.2 j h⟩⟩⟩

def blocked (M : Mask m q) (k : Nat) (t : Transcript (User m)) (b : User m) :=
  bans k t b ∩ demand M t b

def price (M : Mask m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  cost (want hh i t) (blocked M k t)

variable {bad : User m → Nat → Prop}

theorem read (run : Replay.RealLog q hh k t) :
    r ∈ demand (restrictMask M ((chart q bad).policy.atLog t)) t b ↔
      r ∈ demand M t b ∧ ¬ bad b r := by
  simp only [mem_demand,restrictMask,Bool.and_eq_true,RunBook.initial]
  constructor
  · rintro (⟨⟨on,yes⟩,rfl⟩|⟨j,⟨on,keep⟩,up,rfl⟩)
    · exact ⟨.inl ⟨on,rfl⟩,yes⟩
    exact ⟨.inr ⟨j,on,up,rfl⟩,(RunBook.selected run up).mp keep⟩
  rintro ⟨(⟨on,rfl⟩|⟨j,on,up,rfl⟩),yes⟩
  · exact .inl ⟨⟨on,yes⟩,rfl⟩
  exact .inr ⟨j,⟨on,(RunBook.selected run up).mpr yes⟩,up,rfl⟩

theorem outside (run : Replay.RealLog q hh k t) :
    (restrictMask M ((chart q bad).policy.atLog t)).OutsideWallet t.log k ↔
      ∀ b, ∀ r ∈ blocked M k t b, bad b r := by
  rw [Turns.outside_iff run.log]
  constructor
  · intro yes b r mem
    obtain ⟨ban,sel⟩ := mem_inter.mp mem
    exact of_not_not fun no ↦ disjoint_left.mp (yes b) ((read run).mpr ⟨sel,no⟩) ban
  intro ok b
  refine disjoint_left.mpr fun r mem ban ↦ ?_
  obtain ⟨sel,no⟩ := (read run).mp mem
  exact no (ok b r (mem_inter.mpr ⟨ban,sel⟩))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
