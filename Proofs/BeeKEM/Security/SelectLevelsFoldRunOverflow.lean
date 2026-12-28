module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunRules
public import Proofs.BeeKEM.Security.SelectLevelsFoldCausalGap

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

namespace RunMenu

open Levels.RunBook
open Varying (height poly_height)
open Registration
open Levels.Online.Adaptive.Ordinal (Chart)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable (pm : PolyBound m) (pq : PolyBound q) (R : Nat) (d : Target.Selectors m q)

def overflow : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ Cuts.Full (Varying.positive q z) k (d z).2.2.1 t ∧
    R < price (Varying.positive q z) k (d z).2.2.1 t

theorem gap_iff : RealIff q ((rules pm pq R).gap d (Family.Policies.Slice.clear d))
    (overflow R d) := by
  intro z k pos le t run
  constructor
  · rintro ⟨⟨_,_,_,no,hit⟩,miss⟩
    have full := of_not_not fun bad ↦ no ((Threshold.overdue_iff d pos run).mpr ⟨hit,bad⟩)
    exact ⟨hit,full,lt_of_not_ge fun bound ↦
      miss ((covers_iff pm pq R d run hit).mpr ⟨full,bound⟩)⟩
  rintro ⟨hit,full,lt⟩
  exact ⟨⟨pos,le,run,fun bad ↦ ((Threshold.overdue_iff d pos run).mp bad).2 full,hit⟩,
    fun cover ↦ lt.not_ge ((covers_iff pm pq R d run hit).mp cover).2⟩

def payable : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t →
    Cuts.Full (Varying.positive q z) k (d z).2.2.1 t ∧
    price (Varying.positive q z) k (d z).2.2.1 t ≤ R

theorem adequate : (rules pm pq R).Adequate d (payable R d) :=
  fun _ _ _ _ _ run hit yes ↦ (covers_iff pm pq R d run hit).mpr (yes hit)

theorem snapshots {z k : Nat} {t : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (yes : overflow R d z k t) : R < (counters t).card :=
  yes.2.2.trans_le (price_counters yes.2.1 run)

theorem old_rows {z k : Nat} {t : Transcript (User (m z))} (pos : 1 ≤ k)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (yes : overflow R d z k t) :
    R < (LeafChoice.exposed t).card + (billed (Varying.positive q z) k (d z).2.2.1 t).card := by
  rw [← affected_eq run pos]
  exact yes.2.2.trans_le (price_billed run yes.1)

end RunMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
