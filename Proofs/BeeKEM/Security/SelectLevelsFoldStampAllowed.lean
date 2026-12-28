module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampOne
public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoAll
public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsDual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan
open Common.Pack (Labeling)
open Online

namespace Backtrack

variable {i j l : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {k : Nat} {a b c : Coord m q} {x y u : User m} {r n : Nat}

inductive Allowed (k : Nat) (i : Slot q) (t : Transcript (User m)) : Coord m q → Prop where
  | start {a : Coord m q} (on : a ∈ roster i t) (ok : Labeling.permitted k t a = true) :
      Allowed k i t a
  | step {a b : Coord m q} (prev : Allowed k i t a) (edge : Step i t a b)
      (ok : Labeling.permitted k t b = true) : Allowed k i t b

noncomputable def usable (k : Nat) (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) := by
  classical
  exact univ.filter (Allowed k i t)

theorem mem_usable : a ∈ usable k i t ↔ Allowed k i t a := by
  classical
  rw [usable,mem_filter,and_iff_right (mem_univ _)]

theorem Allowed.seen (on : Allowed k i t a) : Seen i t a := by
  induction on with
  | start mem _ => exact .start mem
  | step _ edge _ ih => exact .step ih edge

theorem Allowed.permitted (on : Allowed k i t a) : Labeling.permitted k t a = true := by
  cases on with
  | start _ ok | step _ _ ok => exact ok

theorem usable_subset : usable k i t ⊆ reached i t :=
  fun _ ha ↦ mem_reached.mpr (mem_usable.mp ha).seen

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem full_iff :
    Online.Cuts.Full hh k i t ↔ ∀ a ∈ chosen (required hh i t), Labeling.permitted k t a = true := by
  rw [Online.Cuts.Full,TracePlan.full_iff hh,and_iff_right (run.ready hit),
    Labeling.wallet_iff_permitted]
  simp only [mem_chosen]

theorem full_usable : Online.Cuts.Full hh k i t ↔ chosen (required hh i t) ⊆ usable k i t := by
  rw [full_iff run hit]
  refine ⟨fun ok a on ↦ mem_usable.mpr ?_,fun sub _ ha ↦ (mem_usable.mp (sub ha)).permitted⟩
  suffices ∀ n : Nat, ∀ b ∈ chosen (required hh i t), q+1 - number b = n → Allowed k i t b from
    this _ a on rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hb eq
    by_cases now : b ∈ roster i t
    · exact .start now (ok _ hb)
    obtain ⟨c,hc,edge⟩ := prev run hit.2.2 (mem_sdiff.mpr ⟨hb,now⟩)
    have le := number_le c
    have lt := (edge.data run hit.2.2).1
    exact .step (ih (q+1-number c) (by omega) c hc rfl) edge (ok _ hb)

end Backtrack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
