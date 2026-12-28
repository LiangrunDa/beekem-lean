module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrackResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

def core (u : Many.Test m q) : Many.Test m q := fun z k i t ↦
  ∀ ⦃y⦄, Replay.RealLog (q z) (Varying.positive q z) k y →
    Follows t y → Screen.Accept k i.val y → u z k i y

theorem core_image (u : Many.Test m q) : Output.Sub (image (core u)) u := by
  refine ⟨0,?_⟩
  rintro z k _ _ _ i y run hit ⟨t,follow,_,ok⟩
  exact ok run follow hit

theorem to_core (keep : Stable u) : Output.Sub u (core u) :=
  ⟨0,fun _ _ _ _ _ _ _ _ old has _ _ follow hit ↦ keep follow old hit has⟩

theorem fewer {U : Type} {xs ys : List (Query U)} (ed : List.Forall₂ Phase.Weakens xs ys) :
    xs = ys ∨ challengeCount ys < challengeCount xs := by
  induction ed with
  | nil => exact .inl rfl
  | @cons x y xs ys step _ ih =>
    rw [Phase.challengeCount_cons,Phase.challengeCount_cons]
    cases step with
    | same =>
      rcases ih with eq | lt
      · exact .inl (by rw [eq])
      exact .inr (Nat.add_lt_add_left lt _)
    | hide =>
      right
      simp only [Query.isChallenge,Bool.false_eq_true,ite_false,ite_true]
      rcases ih with eq | lt
      · rw [eq]
        omega
      omega

theorem unchanged {t : Transcript (User (m z))} {i : Slot (q z)}
    (one : challengeCount t.log ≤ 1) (ok : Screen.Accept k i.val t) (pub : t.autoWin = false)
    (has : u z k i t) : core u z k i t := by
  intro y run follow hit
  obtain ⟨_,_,ask⟩ := hit.2.1
  have pos := Phase.count_positive ask
  have logs := (fewer follow.edits).resolve_right (by omega)
  have flags : y.autoWin = false := by cases run; rfl
  have eq : t = y := by
    have d := follow.dag
    have g := ok.1.2.trans hit.1.2.symm
    cases t
    cases y
    exact by simp only [Transcript.mk.injEq]; exact ⟨d.symm,logs,g,pub.trans flags.symm⟩
  exact eq ▸ has

theorem one_run {Ω : Type} {V : Suite} {n : Nat}
    {G : Data (User (m z)) Ω V n} {f : Transform Ω n} {x : Ω}
    {B : Veil.Player (User (m z)) V n}
    (one : Once B)
    (yes : ∀ b ξ, let t := Public.visible ((G.derived f).game.run B k (fun _ ↦ b) (x,ξ))
                  t.guess = true → Many.someSlot u z k t) :
    Runs (core u) z k G f x B := by
  intro w ξ
  let H := (G.derived f).game
  have eq : H.run B k w (x,ξ) = H.run B k (fun _ ↦ w 0) (x,ξ) :=
    H.run_congr (one.count H k) (fun j hj ↦ by rw [show j = 0 by omega]) _
  rw [eq]
  intro t i hit
  obtain ⟨j,old,has⟩ := yes (w 0) ξ hit.1.2
  have unique : challengeCount t.log ≤ 1 := one.count H _ _ _
  obtain ⟨_,_,hi⟩ := hit.2.1
  obtain ⟨_,_,hj⟩ := old.2.1
  have same : i = j := Fin.ext (Nat.succ.inj
    (Query.challenge.inj (Phase.unique_challenge unique hi hj)).2.2)
  exact unchanged unique hit rfl (same.symm ▸ has)

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
