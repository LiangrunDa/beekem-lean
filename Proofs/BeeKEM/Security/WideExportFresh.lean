module

public import Proofs.BeeKEM.Security.LiveDerivedTree
public import Proofs.BeeKEM.Security.LiveWaveBounds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open MeasureTheory IdealSecret SingleChallenge

variable {U T Ω : Type} {P : Suite} {n q : Nat}

namespace Public

variable (out : Root U P → Bits n) (j : Nat)

theorem reading_fresh (r : Request U) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T)
    (tail : ∀ z, ((go z).fill out).Fresh (fun _ o ↦ o) (fun i ↦ j + r.cost ≤ i)) :
    ((reading r j a go).fill out).Fresh (fun _ o ↦ o) (fun i ↦ j ≤ i) := by
  cases eq : a.reply with
  | inl y =>
    simp only [reading, eq]
    exact (tail _).mono fun _ h ↦ by omega
  | inr v =>
    cases v with
    | none =>
      simp only [reading, eq]
      exact (tail _).mono fun _ h ↦ by omega
    | some p =>
      cases r with
      | challenge u c =>
        simp only [reading, eq, Program.fill, ReadTree.Fresh]
        simp only [Request.cost] at tail
        exact ⟨le_rfl, fun _ ↦ (tail _).mono fun i h ↦ by dsimp at h ⊢; omega⟩
      | _ =>
        simp only [reading, eq, Program.fill, ReadTree.Fresh]
        exact fun _ ↦ (tail _).mono fun _ h ↦ by omega

variable [DecidableEq U] (I : Inputs U P) (k : Nat)

theorem Inputs.script_fresh (s : State U P) (save : Transcript U → T)
    (a : Strategy U (Controller.Reply n (Reply U P))) :
    ((I.script k s j save a).fill out).Fresh (fun _ o ↦ o) (fun i ↦ j ≤ i) := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r next ih =>
    rw [script]
    exact reading_fresh out j _ _ _ (fun z ↦ ih z _ _ _)

theorem Inputs.tree_fresh (A : Game.Player U (Controller.Reply n (Reply U P))) :
    ((I.tree A k).fill out).Fresh (fun _ o ↦ o) (fun _ ↦ True) :=
  (I.script_fresh out 0 k (none, ∅) id (A (.inl (.ready I.initial)))).mono fun _ _ ↦ trivial

end Public

namespace Data

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (B : Ω → Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)

def derivedView (x : Ω) :=
  ((D.publicInputs x).tree (B x) k).fill (fun p ↦ f x p.op (D.rootOutput x p))

def derivedEvent (b : Bool) : Set (Coins Ω (Bits n)) :=
  {ω | Game.Accept k true ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω)}

theorem derived_first : D.derivedEvent f B k true =
    Position.stage (D.derivedView f B k) (Game.Accept k true) 0 := by
  ext ω
  rw [derivedEvent, Position.stage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    D.derived_accept f k (B ω.1) ω.1 ω.2]
  rw [show Controller.schedule (fun _ ↦ true) ω.2 = ReadTree.cut 0 ω.2 by
    funext e j z
    simp [Controller.schedule, ReadTree.cut]]
  rfl

theorem derived_ideal_at (x : Ω) :
    FreshTape.series (uniform n) (Prod.mk x ⁻¹' D.derivedEvent f B k false) =
    FreshTape.series (uniform n)
      {t | Game.Accept k true ((D.derivedView f B k x).eval
        (ReadTree.indexed (fun e _ ↦ e) t))} := by
  let out := fun p ↦ f x p.op (D.rootOutput x p)
  let I := D.publicInputs x
  have eq := ReadTree.change_index (uniform n) (Game.Accept k true) (I.tree_fresh out k (B x))
    (I.tree_once (B x) k out).by_position
  refine Eq.trans (congrArg _ ?_) eq
  ext t
  exact D.derived_accept f k (B x) x t (fun _ ↦ false) true

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem derived_measurable (b : Bool) : MeasurableSet (D.derivedEvent f B k b) := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_run (B x) k (fun _ ↦ b) (Game.Accept k true)).preimage
    (measurable_const.prodMk measurable_id)

theorem derived_last (μ : Measure Ω) (queries : ∀ x, Game.QueryBound (B x) q) :
    law μ (uniform n) (D.derivedEvent f B k false) =
      law μ (uniform n) (Position.stage (D.derivedView f B k) (Game.Accept k true) q) := by
  rw [law, Measure.prod_apply (D.derived_measurable f B k false),
    Measure.prod_apply (Position.stage_past _ _ q).measurableSet]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  refine Eq.trans (D.derived_ideal_at f B k x) (congrArg _ ?_)
  ext t
  simp only [Position.stage, Set.mem_ofPred_eq, Set.mem_preimage, derivedView,
    ((D.publicInputs x).tree_bounded k (queries x) _).last]

end Data
end Proofs.BeeKEM.Security.Live
