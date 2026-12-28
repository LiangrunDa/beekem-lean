module

public import Proofs.BeeKEM.Security.SelectLevelsVeilAll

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

namespace Paths

open Phase.Private.Single
open Phase.Private.Window.Sampler.Bucket (half)
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)

variable {U Y I X : Type}

def Step (r t : Request U) : Prop :=
  r = t ∨ ∃ x c, r = .challenge x c ∧ t = .reveal x c

theorem Step.trans {r t w : Request U} (a : Step r t) (b : Step t w) : Step r w := by
  rcases a with rfl|⟨x,c,rfl,rfl⟩
  · exact b
  rcases b with rfl|⟨y,d,h,_⟩
  · exact .inr ⟨_,_,rfl,rfl⟩
  · contradiction

inductive From : Strategy U Y → Strategy U Y → Prop
  | stop (a) (b : Bool) : From a (.stop b)
  | ask {r t : Request U} {a b : Y → Strategy U Y}
      (same : Step r t) (pick : Y → Y) (tail : ∀ y, From (a (pick y)) (b y)) :
      From (.ask r a) (.ask t b)

variable {a b c : Strategy U Y}

theorem From.trans (left : From a b) (right : From b c) : From a c := by
  induction left generalizing c with
  | stop => cases right; exact .stop _ _
  | ask same f _ ih =>
    cases right with
    | stop => exact .stop _ _
    | ask next g tail =>
      exact .ask (same.trans next) (f ∘ g) fun y ↦ ih _ (tail y)

theorem From.of_cut (cut : Cut a b) : From a b := by
  induction cut with
  | stop => exact .stop _ _
  | ask _ ih => exact .ask (.inl rfl) id ih

theorem From.never (sub : From a b) (ok : NoCompromise a) : NoCompromise b := by
  induction sub with
  | stop => trivial
  | ask same f _ ih =>
    refine ⟨?_,fun y ↦ ?_⟩
    · rcases same with rfl | ⟨x,i,rfl,rfl⟩
      · exact ok.1
      · exact fun _ eq ↦ nomatch eq
    exact ih y (ok.2 _)

theorem routed [DecidableEq I] (F : Route.Plan U Y X I) (i : I) (A : Game.Player U Y)
    (y : Y) : From (A y) (F.trim i A y) :=
  .of_cut (F.trimmed i _ _).1

variable {P : Suite} {n k lo hi Q N : Nat} [DecidableEq U]

theorem wrapped (p : Fin lo → Bits n) (g : Phase.Seen U P) (qs : List (Query U))
    (j : Nat) (a : Phase.Play U P n) : From a (Phase.wrap k hi p g qs j a) := by
  induction a generalizing g qs j with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [Phase.wrap]
    refine .ask ?_ (Phase.respond p j r) fun _ ↦ ih _ _ _ _
    cases r with
    | challenge x c =>
      rw [Phase.send]
      split
      · exact .inl rfl
      · exact .inr ⟨_,_,rfl,rfl⟩
    | _ => exact .inl rfl

theorem stage (J : Phase.Partition Q N) (k : Nat) (d : Phase.Seed n N Q)
    (A : Phase.Player U P n) (y) : From (A y) (Phase.stage J k d A y) := by
  unfold Phase.stage Phase.segment Phase.player
  exact wrapped _ _ _ _ _

end Paths

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
