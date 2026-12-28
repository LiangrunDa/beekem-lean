module

public import Proofs.BeeKEM.Security.TwoDraw
public import Proofs.BeeKEM.Security.PathCorrect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Two

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n : Nat} {K : Keys P} {e : P.SK ↪ Bits n}
    {A : Game.Player Bool (Pair.Response P n)} {k q : Nat}

def machine (a top : P.PK) (vs : Fin 2 → Version P) : Public.Inputs Bool P where
  initial := initial (P := P) a (recipient vs)
  patch _ _ _ := patch top vs
  compromise _ _ := []

def simulator (P : Suite) (n : Nat) : Simulator Bool P (Side Unit n 2) n 2 2 :=
  fun w a top vs ↦
    ⟨1, w.2, machine a top vs, fun _ _ _ ↦ false⟩

def Single (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (A : Game.Player Bool (Pair.Response P n)) (x : Draw P) : Prop :=
  let I := (generate K e).publicInputs x
  I.Single k A false 2 (Pair.tree I)

theorem sample_fits (fill : P.SK) {x : Draw P} (v : Valid K x)
    (one : Single K e k A x) (t : Position.Prefix (Bits n) 2) :
    (generate K e).Fits A k fill (simulator P n) (1, x, t) (attach x t) := by
  let s := simulator P n ((), t) x.1.1.1 x.1.1.2.1 (framesOf x)
  let D := generate K e
  change s.Matches k A (D.encode fill) D (1, x, t) (e x.1.1.2.2)
  apply Render.single_match (D := D) (s := s) (x := (1, x, t)) (u := false) (m := 2)
    (tree := Pair.tree (D.publicInputs x)) (A := A) (k := k) one rfl rfl rfl
  · change initial (P := P) x.1.1.1 (peer x) = initial (P := P) x.1.1.1 (recipient (framesOf x))
    rw [recipient_eq]
  · exact congrArg Plan.path (plan_eq false (D.initial x) rfl v)
  · exact congrArg e v.root

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

structure Consistent (S : Sources P Unit) (K : Keys P) : Prop where
  root : ∀ᵐ a ∂S.root, K.sk a.2.1 = a.2.2
  pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2

variable {S : Sources P Unit}

theorem Consistent.valid (v : Consistent S K) : ∀ᵐ x ∂S.inputs width, Valid K x := by
  have a := (S.root_preserving width).quasiMeasurePreserving.ae v.root
  have b := (S.focus_preserving width 0).quasiMeasurePreserving.ae v.pair
  have c := (S.focus_preserving width 1).quasiMeasurePreserving.ae v.pair
  exact (a.and (b.and c)).mono fun _ g ↦ ⟨g.1, g.2.1, g.2.2⟩

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

def delivery (K : Keys P) (e : P.SK ↪ Bits n) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat) :=
  ((generate K e).replay A k fill (simulator P n)).delivery

theorem bound (fill : P.SK) (v : Consistent S K) (queries : Game.QueryBound A q)
    (one : ∀ᵐ x ∂S.inputs width, Single K e k A x) :
    (generate K e).controller.source.game.ki (law (S.inputs width) (uniform n)) A k ≤
      (delivery K e fill A k).expense width (S.withPrefix n 2) := by
  exact (generate K e).fixed_bound A k fill (simulator P n) id queries
    (one.mono fun x o ↦ ⟨false, Pair.tree ((generate K e).publicInputs x), o⟩)
    (MeasurePreserving.id _) ((v.valid.and one).mono fun _ h ↦ sample_fits fill h.1 h.2)

theorem player_bound (fill : P.SK) (v : Consistent S K) (e : P.SK ↪ Bits n)
    (k : Nat) (guess : Pair.Judge P n) :
    (generate K e).controller.source.game.ki (law (S.inputs width) (uniform n))
      (Pair.player guess) k ≤ (delivery K e fill (Pair.player guess) k).expense width
        (S.withPrefix n 2) :=
  bound fill v (Pair.bound guess) (ae_of_all _ fun _ ↦ Pair.single _ k guess)

end Proofs.BeeKEM.Security.Live.Two
