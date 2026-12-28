module

public import Proofs.BeeKEM.Security.SelectLevelsFocusTransfer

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

namespace Spot

open Attention (eligible serves noEdit)
open Replay.Nearby (Deck Near)
open Cost (Tick ViewBound)

open Attention (Law Focus Diffuse remaining Slowly)
open Finset

variable {W : Law m} {d : Target.Selectors m q} {G : Grouping m q} {p r : PublicEvent m}
    {u : Test m q} {F : Score m} {R : Nat → Nat}

def outside (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ base d z k t ∧ ¬ portion d p z k t

def unpaid (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  Attention.plusLate d (portion d (exceptFor p))

theorem actual_outside (d : Target.Selectors m q) (p : PublicEvent m) :
    RealIff q (outside d p) (unpaid d p) := by
  intro z k pos _ t run
  have eq := denied_overdue d z k pos t run.log
  constructor
  · rintro ⟨⟨hit,bad⟩,no⟩
    refine or_iff_not_imp_left.mpr fun early ↦ ?_
    have yes : Attention.eligible d z k t :=
      ⟨trivial,run,hit,bad,not_not.mp fun late ↦ early (eq.mp ⟨hit,late⟩)⟩
    exact ⟨yes,fun ok ↦ no ⟨yes,ok⟩⟩
  rintro (late|⟨yes,fail⟩)
  · have bad := eq.mpr late
    exact ⟨⟨bad.1,Participation.denied_not_free bad⟩,
      fun ok ↦ Attention.disjoint pos ok.1 late⟩
  exact ⟨⟨yes.2.2.1,yes.2.2.2.1⟩,fun ok ↦ fail ok.2⟩

theorem base_eq (d : Target.Selectors m q) (C : References m q) (u : Test m q) :
    rest d C u false = base d := by
  funext z k t
  simp [rest]

theorem remove_portion (add : ∀ z k, Additive (F z k))
    (small : WindowSmall q (variation d (portion d p) G F)) :
    Residual.Close (fun z k ↦ F z (clipped q z k) (base d z (clipped q z k)))
      (fun z k ↦ F z (clipped q z k) (outside d p z (clipped q z k))) := by
  have sub (z k t) (yes : portion d p z k t) : base d z k t :=
    ⟨yes.1.2.2.1,yes.1.2.2.2.1⟩
  refine ((window_iff q _).mpr (sum_small add small)).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have eq : F z j (base d z j) - F z j (outside d p z j) =
      F z j (portion d p z j) :=
    by
      have same : F z j (base d z j) - F z j (portion d p z j) = F z j (outside d p z j) :=
        (add z j).remove (sub z j)
      rw [← same,sub_sub_cancel]
  exact le_of_eq (congrArg (fun x : ℝ ↦ ENNReal.ofReal |x|) eq)

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
