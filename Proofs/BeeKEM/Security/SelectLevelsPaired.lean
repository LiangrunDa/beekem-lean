module

public import Proofs.BeeKEM.Security.SelectLevelsRepeats

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single

namespace Endpoint

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat) (d : Target.Choice m q)
    (p : Ω → Transcript (User m) → Prop) (b : Bool)

def run (ω : Coins Ω (Bits n)) :=
  Public.visible ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω)

def view (ω : Coins Ω (Bits n)) :=
  Screen.view D f k (B ω.1) ω.1 (ReadTree.cut (FlexEnd.At.cut d.2.2.1 b) ω.2)

def realAt (x : Ω) := Screen.view D f k (B x) x (fun _ _ z ↦ z)

theorem real_eq (ω : Coins Ω (Bits n)) :
    run D f B k true ω = realAt D f B k ω.1 := by
  obtain ⟨x,y⟩ := ω
  simp only [run,realAt,D.derived_tree]
  rfl

variable (before : ∀ x, Target.Before d (B x))

include before in
theorem view_eq (ω : Coins Ω (Bits n)) :
    view D f B k d true ω = realAt D f B k ω.1 := by
  rw [view,← at_cut D f B k d true before]
  have eq : ReadTree.cut (Common.cut q true) ω.2 = fun _ _ z ↦ z := by
    funext e j z
    simp [Common.cut,ReadTree.cut]
  rw [eq]
  rfl

variable (limit : ∀ x, Game.QueryBound (B x) (q+1))
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω)

include before limit in
theorem paired (Q : Ω → (Bool → Transcript (User m)) → Prop) :
    law μ (uniform n) {ω | Q ω.1 (fun u ↦ run D f B k u ω)} =
      law μ (uniform n) {ω | Q ω.1 (fun u ↦ view D f B k d u ω)} := by
  let test := fun x t ↦ Q x (fun u ↦ if u then realAt D f B k x else t)
  have left (ω : Coins Ω (Bits n)) :
      (fun u ↦ run D f B k u ω) =
        (fun u ↦ if u then realAt D f B k ω.1 else run D f B k false ω) := by
    funext u
    cases u
    · rfl
    exact real_eq D f B k ω
  have right (ω : Coins Ω (Bits n)) :
      (fun u ↦ view D f B k d u ω) =
        (fun u ↦ if u then realAt D f B k ω.1 else view D f B k d false ω) := by
    funext u
    cases u
    · rfl
    exact view_eq D f B k d before ω
  have eq := law_eq D f B k d test false before limit μ
  simpa only [left,right] using
    (show law μ (uniform n) {ω | test ω.1 (run D f B k false ω)} =
      law μ (uniform n) {ω | test ω.1 (view D f B k d false ω)} from eq)

end Endpoint

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
