module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCodebookAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Varying (height poly_height)
open Registration

namespace Rules

variable (B : Rules m q) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q)

def affordable (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Slice.clear d z k t ∧ ∃ w, (B.entry z k w).cost (Varying.positive q z) k (d z).2.2.1 t ≤ L z

def expensive (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  Screen.Accept k i.val t ∧ ¬overdue d z k t ∧
    ∀ w, L z < (Cuts.total hh k i t).choose ((B.entry z k w).misses hh k i t)

theorem price_gate {z k : Nat} {t : Transcript (User (m z))} (pos : 1 ≤ k) (le : k ≤ q z+2)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) :
    B.affordable d L z k t ↔ (B.encode pm pq).light d L z k t := by
  have eq := B.price_iff pm pq d L z k pos le t run
  simp only [price,Codebook.fits,hit,true_implies] at eq
  rw [affordable,Slice.clear_iff (d := d) pos run hit]
  exact eq

theorem price_detect :
    Slice.Detects d ((B.encode pm pq).gate pm pq d L) (B.affordable d L) := by
  intro z k pos le t run hit
  rw [B.price_gate pm pq d pos le run hit]
  exact (B.encode pm pq).detect pm pq d z k pos le t run hit

theorem price_cover : ((B.encode pm pq).rules pm pq pl d).Adequate d (B.affordable d L) := by
  intro z k pos le t run hit yes
  exact (B.encode pm pq).covers_light pm pq pl d z k pos le t run hit
    ((B.price_gate pm pq d pos le run hit).mp yes)

theorem price_sub :
    RealSub q (Slice.part d (B.affordable d L)) (Slice.part d (Slice.clear d)) :=
  fun _ _ _ _ _ _ yes ↦ ⟨yes.1,yes.2.1⟩

theorem price_failed :
    Slice.failed d (Slice.clear d) (B.affordable d L) = B.expensive d L := by
  funext z k t
  apply propext
  simp only [Slice.failed,Slice.conflict,Slice.high,Slice.part,affordable,expensive,Slice.clear,
    Policy.cost,← not_le,← not_exists]
  tauto

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
