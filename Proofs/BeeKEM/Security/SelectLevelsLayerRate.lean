module

public import Proofs.BeeKEM.Security.SelectLevelsMultiplicity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def publicRate (p : Transcript (User m) → Prop) :=
  originalRate hh K e f k A S (fun _ ↦ p)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem public_sdiff {p w u : Transcript (User m) → Prop} (sub : ∀ t, w t → p t)
    (eq : ∀ t, u t ↔ p t ∧ ¬ w t) (b : Bool) :
    publicRate hh K e f k A S u b =
      publicRate hh K e f k A S p b - publicRate hh K e f k A S w b := by
  let D := generate m q h hh K e
  let V := fun a ↦ Endpoint.actual D f (fun x ↦ A (Derived.tags x)) k (fun _ ↦ a) b
  have mono : V w ⊆ V p := fun _ hit ↦ sub _ hit
  have cut : V u = V p \ V w := Set.ext fun _ ↦ eq _
  change (law (draws S m q h) (uniform n)).real (V u) = _
  rw [cut, measureReal_sdiff mono (Endpoint.measurable _ _ _ _ _ _)]
  rfl

open Phase.Private.Single
variable (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
include locked limit

theorem target_score :
    let D := generate m q h hh K e
    diff (fun b ↦ (law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b)) =
      diff (publicRate hh K e f k A S (Screen.Accept k i.val)) := by
  obtain ⟨d,rfl,before⟩ := locked
  intro D
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  let μ := draws S m q h
  have early : ∀ x, Target.Before d (B x) := fun _ ↦ before _
  have size : ∀ x, Game.QueryBound (B x) (q+1) := fun _ ↦ limit _
  rw [Screen.sum D f B k μ size,Finset.sum_eq_single d.2.2.1]
  · congr 1
    funext b
    unfold publicRate originalRate Measure.real
    rw [Endpoint.law_eq _ _ _ _ d _ _ early size]
    rfl
  · intro j _ ne
    rw [diff,off_target D f B k μ early ne,off_target D f B k μ early ne,sub_zero]
  · simp

end Groups

namespace Wallet

open Groups
variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def tailRate (r : Nat) :=
  publicRate hh K e f k A S (tailEvent r k i)

noncomputable def layerRate (r : Nat) :=
  publicRate hh K e f k A S (layer r k i)

theorem tailRate_zero :
    tailRate hh K e f k A i S 0 = publicRate hh K e f k A S (Screen.Accept k i.val) :=
  congrArg (publicRate hh K e f k A S) (funext fun _ ↦ propext tail_zero)

theorem tailRate_succ (r : Nat) :
    tailRate hh K e f k A i S (r+1) = crossingRate r hh K e f k A i S :=
  congrArg (publicRate hh K e f k A S) (funext fun _ ↦ propext tail_succ)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem layer_eq (r : Nat) (b : Bool) :
    layerRate hh K e f k A i S r b =
      tailRate hh K e f k A i S r b - tailRate hh K e f k A i S (r+1) b :=
  public_sdiff hh K e f k A S (fun _ ↦ tail_mono (Nat.le_succ r)) (fun _ ↦ layer_iff) b

theorem layer_diff (r : Nat) :
    diff (layerRate hh K e f k A i S r) =
      diff (tailRate hh K e f k A i S r) - diff (tailRate hh K e f k A i S (r+1)) := by
  rw [diff,layer_eq,layer_eq,diff,diff,sub_sub_sub_comm]

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
