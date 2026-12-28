module

public import Proofs.BeeKEM.Security.DualLaw
public import Proofs.BeeKEM.Security.LiveForkTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Dual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n : Nat} {K : Keys P} {e : P.SK ↪ Bits n}
    {A : Game.Player Bool (Pair.Response P n)} {k q : Nat}

theorem permitted_eq (I : Public.Inputs Bool P) : permitted I = Fork.roots I := by
  funext p
  unfold permitted
  rw [Bool.exists_bool]
  rfl

theorem adaptive_allowed (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat) (tail : Fork.Tail P n)
    (ok : ∀ xs, Fork.ReadOnly (tail xs)) (x : Draw P) :
    Allowed K e k (Fork.adaptive tail) x := by
  unfold Allowed
  dsimp only
  rw [permitted_eq]
  exact Fork.multi_adaptive _ _ _ ok

theorem player_allowed (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat) (guess : Fork.Judge P n)
    (x : Draw P) : Allowed K e k (Fork.player guess) x := by
  unfold Allowed
  dsimp only
  rw [permitted_eq]
  exact Fork.multi _ _ _

theorem choices_allowed (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (f g j : Fork.Judge P n) (x : Draw P) :
    Allowed K e k (Fork.adaptive (Fork.choices f g j)) x := by
  unfold Allowed
  dsimp only
  rw [permitted_eq]
  exact Fork.multi_choices _ _ _ _ _

def delivery (K : Keys P) (e : P.SK ↪ Bits n) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat) (u : Bool) :=
  ((generate K e).replay A k fill (simulator e u)).delivery

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable {S : Sources P Unit}

noncomputable def expense (S : Sources P Unit) (K : Keys P) (e : P.SK ↪ Bits n) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat) (u : Bool) :=
  (delivery K e fill A k u).expense Two.width ((source S).withPrefix n (index u + 1))

omit [Countable P.DK] [MeasurableSingletonClass P.DK] in
theorem at_position (u : Bool) (fill : P.SK) (v : Two.Consistent S K)
    (many : ∀ᵐ x ∂draws S, Allowed K e k A x) (b : Bool) :
    (generate K e).contribution (draws S) A k (index u) b =
      (delivery K e fill A k u).prob Two.width ((source S).withPrefix n (index u + 1)) 0 b :=
  (generate K e).event_prob A k fill (simulator e u) (split u) (split_preserving S u)
    (((valid S v).and many).mono fun _ ok ↦ sample_fits fill u ok.1 ok.2) b

omit [Countable P.DK] [MeasurableSingletonClass P.DK] in
theorem signed_paths (queries : Game.QueryBound A q)
    (many : ∀ᵐ x ∂draws S, Allowed K e k A x) :
    (generate K e).controller.source.game.ki (law (draws S) (uniform n)) A k =
      |diff ((generate K e).contribution (draws S) A k (index false)) +
        diff ((generate K e).contribution (draws S) A k (index true))| := by
  let D := generate K e
  have ok : ∀ᵐ x ∂draws S, ∃ roots, (D.publicInputs x).Multi k A roots ∧
      ∀ p, roots p → p.op - 1 ∈ ({1,2} : Finset Nat) := by
    refine many.mono fun x a ↦ ⟨permitted (D.publicInputs x), a, ?_⟩
    rintro _ ⟨u, rfl⟩
    cases u <;> simp [address, index]
  rw [D.ki_roots queries {1,2} ok, Finset.sum_pair (by decide : (1 : Nat) ≠ 2)]
  rfl

theorem bound (fill : P.SK) (v : Two.Consistent S K) (queries : Game.QueryBound A q)
    (many : ∀ᵐ x ∂draws S, Allowed K e k A x) :
    (generate K e).controller.source.game.ki (law (draws S) (uniform n)) A k ≤
      expense S K e fill A k false + expense S K e fill A k true := by
  have term (u : Bool) :
      |diff ((generate K e).contribution (draws S) A k (index u))| ≤ expense S K e fill A k u := by
    rw [diff, at_position u fill v many true, at_position u fill v many false]
    exact Delivery.bound _ _ _
  rw [signed_paths queries many]
  exact (abs_add_le _ _).trans (add_le_add (term false) (term true))

theorem choices_bound (fill : P.SK) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (k : Nat) (f g j : Fork.Judge P n) :
    let B := Fork.adaptive (Fork.choices f g j)
    (generate K e).controller.source.game.ki (law (draws S) (uniform n)) B k ≤
      expense S K e fill B k false + expense S K e fill B k true :=
  bound fill v (Fork.choices_bound f g j) (ae_of_all _ (choices_allowed K e k f g j))

end Proofs.BeeKEM.Security.Live.Dual
