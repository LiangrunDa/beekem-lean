module

public import Proofs.BeeKEM.Security.SelectLevelsPaddingLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {Q : Nat} (le : q ≤ Q)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)

local notation "D" => generate m q h hh K e
local notation "J" => generate m Q h hh K e

theorem visible (x : Draw P m Q h) (k : Nat) (B : Player P n m)
    (queries : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) ≤ h)
    (f : Transform (Draw P m q h) n) (g : Transform (Draw P m Q h) n)
    (same : ∀ j ≤ q+1, f (project le x) j = g x j) (w : Nat → Bool) (t : Nat → Bits n) :
    Public.visible (((D).derived f).game.run B k w (project le x,t)) =
      Public.visible (((J).derived g).game.run B k w (x,t)) := by
  rw [Data.derived_tree,Data.derived_tree]
  exact congrArg (fun a ↦ a.eval (Controller.schedule w t))
    (views le hh K e x k B queries room f g same)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit) (k : Nat) (A : Derived.Tagged P n m q)
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) ≤ h)

include limit room in
theorem step (f : Transform (Draw P m q h) n) (g : Transform (Draw P m Q h) n)
    (same : ∀ x j, j ≤ q+1 → f (project le x) j = g x j)
    (p : Draw P m q h → Transcript (User m) → Prop) (b : Bool) :
    Groups.originalRate hh K e f k A S p b =
      Groups.originalRate hh K e g k (fun ids ↦ A (ids ∘ Collect.slot le)) S
        (fun x ↦ p (project le x)) b := by
  let mp := (preserving le S m h).prod
    (MeasurePreserving.id (Measure.infinitePi fun _ : Nat ↦ uniform n))
  have ms := Endpoint.measurable (D) f (fun y ↦ A (Derived.tags y)) k p b
  refine (mp.measureReal_preimage ms.nullMeasurableSet).symm.trans ?_
  unfold Groups.originalRate
  congr 1
  ext ⟨x,t⟩
  exact iff_of_eq (congrArg (p (project le x))
    (visible le hh K e x k (A (Derived.tags (project le x))) (limit _) room f g (same x)
      (fun _ ↦ b) t))

include limit room in
theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) :
    Derived.rate hh K e enc decode S A k =
      Derived.rate hh K e enc decode S (fun ids ↦ A (ids ∘ Collect.slot le)) k := by
  funext b
  refine step le hh K e S k A limit room (Derived.transform enc decode)
    (Derived.transform enc decode) ?_ (fun _ ↦ Game.Accept k true) b
  intro x j small
  funext z
  simp only [Derived.transform,tags_project,Function.comp_apply,slot_eq le small]

include le room in
theorem raw_rate (B : Player P n m) (queries : Game.QueryBound B (q+1)) :
    Plain.rate (q := q) hh K e S B k = Plain.rate (q := Q) hh K e S B k := by
  funext b
  have eq := step le hh K e S k (fun _ ↦ B) (fun _ ↦ queries) room
    Data.unchanged Data.unchanged (fun _ _ _ ↦ rfl) (fun _ ↦ Game.Accept k true) b
  change (law (draws S m q h) (uniform n)).real
    ((D).derivedEvent Data.unchanged (fun _ ↦ B) k b) =
    (law (draws S m Q h) (uniform n)).real
      ((J).derivedEvent Data.unchanged (fun _ ↦ B) k b) at eq
  unfold Data.derivedEvent at eq
  rw [Data.original,Data.original] at eq
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding
