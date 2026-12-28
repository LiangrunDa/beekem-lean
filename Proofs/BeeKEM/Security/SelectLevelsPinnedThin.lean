module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedCase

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

open FinalTests (both missed_iff)

variable (pm : PolyBound m) (pq : PolyBound q) (s : Schedule q)
    (W : Law m) (d : Target.Selectors m q) (b : Nat)

def eligibleTest := missedTest pm pq d (References.empty m q)

noncomputable def thinTest :=
  both (eligibleTest pm pq d) (missedTest pm pq d (Attention.sweep W d b))

theorem thin_on (z k t) (yes : ((thinTest pm pq W d b).run z k t).value = true) :
    ((eligibleTest pm pq d).run z k t).value = true :=
  (Cost.Tick.both_true _ _).mp yes |>.1

theorem thin_iff :
    RealIff q (event (thinTest pm pq W d b)) (remaining W d (fun _ ↦ b)) := by
  intro z k pos le t run
  have eq : event (thinTest pm pq W d b) z k t ↔
      event (eligibleTest pm pq d) z k t ∧
      event (missedTest pm pq d (Attention.sweep W d b)) z k t := by
    simp only [thinTest,FinalTests.event,EndFilter.scored,FinalTests.both,Cost.Tick.both_true]
    exact ⟨fun yes ↦ ⟨⟨yes.1,yes.2.1⟩,yes.1,yes.2.2⟩,
      fun yes ↦ ⟨yes.1.1,yes.1.2,yes.2.2⟩⟩
  rw [eq,eligibleTest,FinalTests.eligible_iff pm pq d z k pos le t run,missed_iff pm pq d _ z k pos le t run]
  exact ⟨And.right,fun h ↦ ⟨h.1,h⟩⟩

def Spread (s : Schedule q) (b : Nat) (d : Target.Selectors m q) (W : Law m) : Prop :=
  ∀ z, ∀ c : Replay.Mixed.Seed (m z) (q z) (height q z),
    (z : ℝ≥0∞)^b * (W z (s.win z)).value (fun t ↦
      Attention.eligible d z (s.win z) t ∧ serves d z (s.win z) c t) ≤ 1

theorem spread {V : Law m}
    (part : ∀ z (p : Transcript (User (m z)) → Prop), (∀ t, p t → t.guess = true) →
      (V z (s.win z)).value p = (W z (s.win z)).value
        (fun t ↦ p t ∧ ((thinTest pm pq W d b).run z (s.win z) t).value = true)) :
    Spread s b d V := by
  intro z c
  let k := s.win z
  have cap : (z : ℝ≥0∞)^b * (W z k).value (fun t ↦ remaining W d (fun _ ↦ b) z k t ∧
      serves d z k c t) ≤ 1 := by
    rw [Attention.remaining_eq,← Nat.cast_pow]
    exact (W z k).remainder _ _ _ c
  rw [part _ _ (fun _ yes ↦ yes.1.2.2.1.1.2)]
  refine le_trans (mul_le_mul_right ((W z k).mono ?_) _) cap
  rintro t ⟨⟨yes,served⟩,gate⟩
  exact ⟨(thin_iff pm pq W d b z k (s.pos z) (s.cap z) t yes.2.1).mp
    ⟨yes.2.2.1.1,gate⟩,served⟩

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
