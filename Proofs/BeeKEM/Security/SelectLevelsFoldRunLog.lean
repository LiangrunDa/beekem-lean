module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunOptimal
public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalErrors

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

def present (q : Nat) (t : Transcript (User m)) := demand (Profile.entire m q) t

def forbidden (q k : Nat) (t : Transcript (User m)) (b : User m) :=
  bans k t b ∩ present q t b

theorem present_of {M : Mask m q} (mem : r ∈ demand M t b) : r ∈ present q t b := by
  rcases mem_demand.mp mem with ⟨_,rfl⟩|⟨j,_,rot,rfl⟩
  · exact mem_demand.mpr (.inl ⟨rfl,rfl⟩)
  exact mem_demand.mpr (.inr ⟨j,rfl,rot,rfl⟩)

theorem roof_le (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) (b : User m) :
    roof (want hh i t b) ≤ q+1 :=
  Finset.sup_le (f := id) fun _ mem ↦
    (Turns.want_le run hit.2.2 mem).trans (Online.Adaptive.Ordinal.target_le run hit b)

theorem full_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Online.Cuts.Full hh k i t ↔ ∀ b, Disjoint (want hh i t b) (forbidden q k t b) := by
  rw [Online.Cuts.Full,TracePlan.full_iff hh,and_iff_right (run.ready hit),
    Turns.outside_iff run.log]
  exact forall_congr' fun b ↦ ⟨fun ok ↦ ok.mono_right inter_subset_left,
    fun ok ↦ disjoint_left.mpr fun _ mem bad ↦
      disjoint_left.mp ok mem (mem_inter.mpr ⟨bad,present_of mem⟩)⟩

noncomputable def chart (q : Nat) (bad : User m → Nat → Prop) : Chart m q := by
  classical
  exact ⟨fun b ↦ decide (¬bad b 0),fun b u ↦ decide (¬bad b u.val)⟩

variable {bad : User m → Nat → Prop}

theorem initial : ((chart q bad).policy.atLog t).initial b = true ↔ ¬bad b 0 := by
  classical
  change (chart q bad).initial b = true ↔ _
  simp [chart]

theorem selected (run : Replay.RealLog q hh k t) (rot : Query.update b (j.val+1) ∈ t.log) :
    ((chart q bad).policy.atLog t).row j = true ↔ ¬bad b (atSlot t j b) := by
  change (chart q bad).policy.rows t j = true ↔ _
  rw [Chart.selected _ run rot]
  simp only [chart,index_eq (issued_le run rot),decide_eq_true_eq]

theorem read_iff (run : Replay.RealLog q hh k t) :
    r ∈ demand ((chart q bad).policy.atLog t) t b ↔ r ∈ present q t b ∧ ¬bad b r := by
  constructor
  · intro mem
    refine ⟨present_of mem,?_⟩
    rcases mem_demand.mp mem with ⟨on,rfl⟩|⟨j,on,rot,rfl⟩
    · exact initial.mp on
    exact (selected run rot).mp on
  rintro ⟨mem,free⟩
  rcases mem_demand.mp mem with ⟨_,rfl⟩|⟨j,_,rot,rfl⟩
  · exact mem_demand.mpr (.inl ⟨initial.mpr free,rfl⟩)
  exact mem_demand.mpr (.inr ⟨j,(selected run rot).mpr free,rot,rfl⟩)

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
