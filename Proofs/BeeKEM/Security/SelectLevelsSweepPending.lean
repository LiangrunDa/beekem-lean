module

public import Proofs.BeeKEM.Security.SelectLevelsSweepSlow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}
variable {R U : Nat → Nat} {a b : Nat}

def noEdit : Threshold (fun _ ↦ 1) := ⟨fun _ _ ↦ 0,fun _ _ ↦ Nat.zero_le _⟩

def plusLate (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ overdue d z k t ∨ p z k t

noncomputable def layer (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) :=
  plusLate d (remaining W d R)

theorem disjoint {z k : Nat} (pos : 1 ≤ k) {t : Transcript (User (m z))}
    (yes : eligible d z k t) : ¬ overdue d z k t := by
  intro late
  exact ((denied_overdue d z k pos t yes.2.1.log).mpr late).2 yes.2.2.2.2

theorem covered_iff {z k : Nat} {t : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) :
    Replay.Nearby.Near (C.table z k) k 0 (d z).2.2.1 t ↔
      ∃ a, serves d z k (C.table z k a) t := by
  rw [RowBox.near_iff]
  exact exists_congr fun _ ↦ Density.serves_zero run

theorem pending_iff (C : References m q) (d : Target.Selectors m q) :
    RealIff q (C.pending noEdit d) (plusLate d (missed d C)) := by
  intro z k pos _ t run
  have eq := denied_overdue d z k pos t run.log
  have near := covered_iff (C := C) (d := d) run
  constructor
  · rintro ⟨hit,none,bad⟩
    refine or_iff_not_imp_left.mpr fun early ↦ ⟨⟨trivial,run,hit,bad,?_⟩,?_⟩
    · exact not_not.mp fun no ↦ early (eq.mp ⟨hit,no⟩)
    exact fun j ok ↦ none (near.mpr ⟨j,ok⟩)
  rintro (late|⟨⟨_,_,hit,bad,_⟩,none⟩)
  · have no := eq.mpr late
    exact ⟨no.1,fun yes ↦ no.2 ((run.checked no.1).mp yes.full),Participation.denied_not_free no⟩
  exact ⟨hit,fun yes ↦ by
    obtain ⟨j,ok⟩ := near.mp yes
    exact none j ok,bad⟩

theorem between (W : Law m) (d : Target.Selectors m q) (b : Nat) :
    BetweenEvents q (layer W d (fun _ ↦ b)) ((sweep W d b).pending noEdit d)
      (exceptFor (fun _ _ _ ↦ True)) := by
  intro z k pos le t run
  have iff := pending_iff (sweep W d b) d z k pos le t run
  exact ⟨iff.mpr,fun hit ↦ .inl (iff.mp hit)⟩

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
