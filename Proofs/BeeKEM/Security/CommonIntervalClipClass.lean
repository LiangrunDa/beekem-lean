module

public import Proofs.BeeKEM.Security.CommonIntervalClipWarm
public import Proofs.BeeKEM.Security.CommonAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Growing.RepeatedRecovery.Broadcast

section Finite

variable {P : Suite} {m q h n k more limit : Nat} {a : User m} {B : Player P n m}

structure Counted (a : User m) (q : Nat) (B : Player P n m) : Prop where
  limit : Game.QueryBound B (q+1)
  visible : ∀ {h : Nat} (D : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (x : Draw P m q h) (k : Nat)
    (y : Nat → Bits n) (w : Nat → Bool),
    ∃ more, Seen D f x k (fun _ ↦ B) a more
      (Public.visible ((D.derived f).game.run B k w (x,y)))

theorem AdaptiveStops.counted {A : Player P (n+1) m} (ok : AdaptiveStops a q A) :
    Counted a q A :=
  ⟨ok.limit, fun D f x k y w ↦ ok.seen (A := fun _ ↦ A) D f x y w k⟩

theorem Counted.dynamic {select : CommonRound.Dynamic.Early P m limit}
    (ok : CommonRound.Dynamic.Policy a more select B) (room : CommonRound.edge limit more ≤ q+1)
    (budget : Game.QueryBound B (q+1)) : Counted a q B :=
  ⟨budget, fun D f x k y w ↦ ⟨more, seen_dynamic D f x k (fun _ ↦ B) y w ok room⟩⟩

theorem Counted.fixed {p : Nat} (ok : CommonRound.Policy a p more B)
    (room : CommonRound.edge p more ≤ q+1) (budget : Game.QueryBound B (q+1)) :
    Counted a q B :=
  dynamic (CommonRound.Dynamic.fixed (p := Fin.last p) ok) room budget

theorem Counted.choose (limit : Game.QueryBound B (q+1))
    (each : ∀ pk, ∃ B' : Player P n m, Counted a q B' ∧
      B (.inl (.ready pk)) = B' (.inl (.ready pk))) : Counted a q B := by
  refine ⟨limit, ?_⟩
  intro h D f x k y w
  obtain ⟨B', ok, eq⟩ := each (D.initial x)
  have actual : (D.derived f).game.run B k w (x,y) =
      (D.derived f).game.run B' k w (x,y) :=
    congrArg ((D.derived f).game.execute k (x,y) w 0 ((D.derived f).game.init k (x,y)).1) eq
  rw [actual]
  obtain ⟨count, p, report, room, run⟩ := ok.visible D f x k y w
  refine ⟨count, p, ?_, room, run⟩
  unfold Auto.summary Auto.position Auto.run at report ⊢
  dsimp only
  rw [eq]
  exact report

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem checked (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (S : Sources P Unit) (founder : Tags P q → User m)
    {A : Derived.Tagged P n m q} (ok : ∀ tag, Counted (founder tag) q (A tag)) :
    Auto.Checked (endings m q) (all m) k (fun tag ↦ others (founder tag))
      (fun _ ↦ counter P n m) D f A S := by
  refine Filter.Eventually.of_forall fun x y score ↦ ?_
  obtain ⟨_, run⟩ := (ok (Derived.tags x)).visible D f x k y (fun _ ↦ false)
  exact (run.offers (Timing.actual_derived D k (x,y) (fun _ ↦ false)
    (A (Derived.tags x)) f) score.1).2

end Finite

variable {P : Nat → Suite} {I : Nat → Type} {bits m q h : Nat → Nat}

def program (P : Nat → Suite) (bits q : Nat → Nat) (founder : ∀ z, I z → User (m z)) :
    Auto.Scheme P (fun _ ↦ Nat) I bits m q (fun z ↦ q z+2) where
  menu z _ := endings (m z) (q z)
  initial z _ i := others (founder z i)
  look z _ _ := counter (P z) (bits z) (m z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))

theorem rare {A : Derived.Actors P bits m q}
    (founder : ∀ z, Tags (P z) (q z) → User (m z))
    (ok : ∀ z tag, Counted (founder z tag) (q z) (A z tag)) :
    Auto.ExceptionsRare (program P bits q founder) hh K e S f A := by
  apply Auto.of_checked
  intro z k _
  exact checked _ (f z) (S z) (founder z) (ok z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span
