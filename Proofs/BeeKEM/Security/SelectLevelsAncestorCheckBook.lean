module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckRun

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

namespace Ancestry

open AncestorCheck (Token Report)
variable (pm : PolyBound m) (pq : PolyBound q)

def groups : Grouping m q where
  size z := AncestorCheck.width (m z) (q z)
  poly := AncestorCheck.width_poly pm pq
  part z k i t := AncestorCheck.encode _ _ (AncestorCheck.read (height q z) k i t).value
  code z k := ⟨fun i t ↦
    let out := AncestorCheck.read (height q z) k i t
    ⟨AncestorCheck.encode _ _ out.value,out.steps+20⟩,fun _ _ ↦ rfl⟩
  time := ⟨_,(AncestorCheck.read_poly pm pq (poly_height pq)).add (PolyBound.const 20),
    fun z k _ i _ len views ↦ Nat.add_le_add_right
      (AncestorCheck.read_steps (Varying.positive q z) k i len views) 20⟩

def audit (d : Target.Selectors m q) : Spot.Test m q :=
  ⟨fun z k ↦ AncestorCheck.audit (height q z) k (d z).2.2.1,
    _,AncestorCheck.audit_poly pm pq (poly_height pq),
    fun _ _ _ _ len views ↦ AncestorCheck.audit_steps _ _ _ len views⟩

theorem real (d : Target.Selectors m q) :
    RealIff q (event (audit pm pq d)) (overdue d) :=
  fun z k pos _ t run ↦ (AncestorCheck.audit_iff run).trans
    ((FinalTests.denied_iff _ run).trans (denied_overdue d z k pos t run.log))

abbrev Tokens (m q : Nat → Nat) := ∀ z, Token (m z) (q z)

def decode (j : Choice (groups pm pq)) : Tokens m q :=
  fun z ↦ (AncestorCheck.encode _ _).symm (j z)

def stamp (d : Target.Selectors m q) (j : Choice (groups pm pq)) : Spot.Test m q :=
  cell d (groups pm pq) (audit pm pq d) j

theorem stamp_iff (d : Target.Selectors m q) (j : Choice (groups pm pq))
    (z k : Nat) (t : Transcript (User (m z))) :
    EndFilter.scored ((stamp pm pq d j).run z k) k t ↔
      EndFilter.scored (AncestorCheck.audit (height q z) k (d z).2.2.1) k t ∧
      (AncestorCheck.read (height q z) k (d z).2.2.1 t).value = decode pm pq j z := by
  change FinalTests.event (stamp pm pq d j) z k t ↔ _
  rw [stamp,event_cell]
  exact and_congr_right fun _ ↦ (AncestorCheck.encode _ _).eq_symm_apply.symm

theorem stamp_report (d : Target.Selectors m q) (j : Choice (groups pm pq))
    {z k : Nat} {t : Transcript (User (m z))} (pos : 0 < k) (log : Timing.EntryLog t.dag t.log)
    (len : t.log.length ≤ q z+1) (hit : EndFilter.scored ((stamp pm pq d j).run z k) k t) :
    Screen.Accept k (d z).2.2.1.val t ∧
      Report (Varying.positive q z) k (d z).2.2.1 t (decode pm pq j z) := by
  obtain ⟨bad,eq⟩ := (stamp_iff pm pq d j z k t).mp hit
  rw [← eq]
  exact AncestorCheck.report _ pos log len bad

end Ancestry

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
