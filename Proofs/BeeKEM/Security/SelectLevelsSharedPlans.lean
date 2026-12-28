module

public import Proofs.BeeKEM.Security.SelectLevelsSharedCode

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

namespace Sharing

open Attention (Law mass eligible serves noEdit)
open SharedRows (Template Accepts)

variable {d : Target.Selectors m q} {p r : PublicEvent m} {B : Labels m}
    {W : Law m} {C : Guide B q} {z k : Nat}

structure Schedule (m q : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  item : ∀ z, Nat → Fin (size z) → Template (m z) (q z)

variable {D : Schedule m q} {t : Transcript (User (m z))}

noncomputable def plans (d : Target.Selectors m q) (D : Schedule m q) : References m q :=
  ⟨D.size,D.poly,fun z k j ↦ SharedRows.code (Varying.positive q z) (d z).2.2.1 (D.item z k j)⟩

def covered (d : Target.Selectors m q) (D : Schedule m q) : PublicEvent m :=
  fun z k t ↦ ∃ j, Accepts (Varying.positive q z) k (d z).2.2.1 t (D.item z k j)

def missing (d : Target.Selectors m q) (p : PublicEvent m) (D : Schedule m q) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ ¬covered d D z k t

def fromGuide (B : Labels m) (C : Guide B q) : Schedule m q := ⟨B.size,B.poly,C⟩

noncomputable def menu (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (B : Labels m) :=
  fromGuide B (chosen W d p B)

theorem handles (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) (ok : covered d D z k t) :
    ∃ j, serves d z k ((plans d D).table z k j) t := by
  obtain ⟨j,yes⟩ := ok
  exact ⟨j,SharedRows.valid run hit yes⟩

theorem between (d : Target.Selectors m q) (D : Schedule m q) (sub : RealSub q (Attention.eligible d) p) :
    BetweenEvents q (overdue d) ((plans d D).pending noEdit d) (missing d p D) := by
  intro z k pos le t run
  have eq := Attention.pending_iff (plans d D) d z k pos le t run
  refine ⟨fun late ↦ eq.mpr (.inl late),fun bad ↦ ?_⟩
  rcases eq.mp bad with late|⟨yes,no⟩
  · exact .inl late
  refine .inr ⟨sub z k pos le t run yes,fun good ↦ ?_⟩
  obtain ⟨j,ok⟩ := handles run yes.2.2.1 good
  exact no j ok

theorem overdue_sub (d : Target.Selectors m q) (D : Schedule m q) :
    RealSub q (overdue d) (missing d (Shapes.needs d) D) := by
  intro z k pos le t run late
  have lost := (Attention.pending_iff (plans d D) d z k pos le t run).mpr (.inl late)
  exact ⟨⟨lost.1,lost.2.2⟩,fun ok ↦ lost.2.1
    ((Attention.covered_iff (d := d) (C := plans d D) run).mpr (handles run lost.1 ok))⟩

theorem eligible_sub (d : Target.Selectors m q) : RealSub q (Attention.eligible d) (Shapes.needs d) :=
  fun _ _ _ _ _ _ ok ↦ ⟨ok.2.2.1,ok.2.2.2.1⟩

theorem missing_sub (bad : missing d p (fromGuide B C) z k t) : loss d p B C z k t :=
  ⟨bad.1,fun yes ↦ bad.2 ⟨B.key z k t,yes⟩⟩

theorem Thin.few (pm : PolyBound m) (pq : PolyBound q) (ok : Thin W d p B) :
    UniformSmall (mass q W (missing d p (menu W d p B))) :=
  (ok.loss_small pm pq).mono (Attention.mass_mono fun _ _ _ _ _ ↦ missing_sub)

end Sharing

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
