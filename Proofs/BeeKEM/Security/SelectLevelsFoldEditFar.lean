module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditRules

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace EditMenu

open Levels.RunBook.Repair
open Varying (height poly_height)
open Registration
open Levels.Online.Adaptive.Ordinal (Chart)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable (pm : PolyBound m) (pq : PolyBound q) (B : Family.Policies.Rules m q)
    (R : Nat) (d : Target.Selectors m q) {z k : Nat} {t : Transcript (User (m z))}

def far : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  Screen.Accept k i.val t ∧ Cuts.Full hh k i t ∧
    ∀ a, R < expense (B.entry z k a) hh k i t

theorem gap_iff : RealIff q ((lift pm pq B R).gap d (Family.Policies.Slice.clear d))
    (far B R d) := by
  intro z k pos le t run
  constructor
  · rintro ⟨⟨_,_,_,no,hit⟩,miss⟩
    have full := of_not_not fun bad ↦ no ((Threshold.overdue_iff d pos run).mpr ⟨hit,bad⟩)
    exact ⟨hit,full,fun a ↦ lt_of_not_ge fun bound ↦
      miss ((covers_iff pm pq B R d run hit).mpr ⟨full,a,bound⟩)⟩
  rintro ⟨hit,full,high⟩
  refine ⟨⟨pos,le,run,fun bad ↦ ((Threshold.overdue_iff d pos run).mp bad).2 full,hit⟩,?_⟩
  intro cover
  obtain ⟨a,le⟩ := ((covers_iff pm pq B R d run hit).mp cover).2
  exact (high a).not_ge le

theorem local_iff (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) (vis : TracePlan.LocalPeers (d z).2.2.1 t) :
    (lift pm pq B R).covers d z k t ↔
      TracePlan.InitialClear k (d z).2.2.1 t ∧
      ∃ a, (wrong (B.entry z k a) (Varying.positive q z) k (d z).2.2.1 t).card ≤ R := by
  rw [covers_iff pm pq B R d run hit,Cuts.Full,run.local_full hit vis]
  simp only [expense,local_charge run hit vis]

def closeRows : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  Screen.Accept k i.val t → Cuts.Full hh k i t → ∃ a,
    let E := wrong (B.entry z k a) hh k i t
    E.card + (related E hh i t).card ≤ R

theorem far_sub : RealSub q (far B R d) (exceptFor (closeRows B R d)) := by
  intro z k _ _ t run yes fit
  obtain ⟨a,le⟩ := fit yes.1 yes.2.1
  exact (yes.2.2 a).not_ge ((charge_rows run yes.1 _ _).trans le)

end EditMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
