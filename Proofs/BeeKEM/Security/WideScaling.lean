module

public import Proofs.BeeKEM.Security.WideBound
public import Proofs.BeeKEM.Security.WideCorrect
public import Proofs.BeeKEM.Security.WavePoolFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

open _root_.Proofs.BeeKEM.Security.Wave

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

abbrev Actors (P : Nat → Suite) (bits m : Nat → Nat) :=
  ∀ z, Player (P z) (bits z) (m z)

abbrev Randomness (P : Nat → Suite) (bits m q h : Nat → Nat) :=
  fun z ↦ Side (P z) (bits z) (m z) (q z) (h z)

abbrev sizes (m q h : Nat → Nat) := fun z ↦ count (m z) (q z) (h z)
abbrev budget (q : Nat → Nat) := fun z ↦ q z + 1

def plans (fill : ∀ z, (P z).SK) (A : Actors P bits m) :
    Plans P (Randomness P bits m q h) bits h (sizes m q h) (budget q) :=
  fun z k ↦ programs (hh z) (e z) (fill z) k (A z) (q z)

noncomputable def inputs (bits : Nat → Nat) :
    ∀ z, Sources (P z) (Randomness P bits m q h z) :=
  fun z ↦ source (S z) (bits z) (m z) (q z) (h z)

def Scope (A : Actors P bits m) : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
    Height (hh z) (K z) (e z) (A z) k x

noncomputable def advantage (A : Actors P bits m) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((generate (m z) (q z) (h z) (hh z) (K z) (e z)).controller.source.game.ki
     (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))) (A z) k)

def Reliable (A : Actors P bits m) : Prop :=
  ∃ f, Negligible f ∧ ∀ z k, 1 ≤ k → ∀ w,
    let D := (generate (m z) (q z) (h z) (hh z) (K z) (e z)).controller
    law (draws (S z) (m z) (q z) (h z)) (uniform (bits z)) {ω |
      ¬ (D.final (A z) k w ω).Correct ∨ (D.source.game.run (A z) k w ω).autoWin = true} ≤ f z

variable {m q h hh K e S} {ε : Nat → ℝ≥0∞}
    {A : Actors P bits m} {fill : ∀ z, (P z).SK}

theorem sizes_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (sizes m q h) := by
  have x := (pq.add (PolyBound.const 1)).mul ph
  exact (pm.add (PolyBound.const 1)).add (x.add x)

theorem confidential (v : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (scope : Scope m q h hh K e S A)
    (tests : Small (plans m q h hh e fill A) (inputs m q h S bits)) :
    UniformSmall (advantage m q h hh K e S A) := by
  let p : Rates (budget q) := fun z k ↦ rates (hh z) (e z) (fill z) k (A z) (S z) (q z)
  have a := tests.reduce (pq.add (PolyBound.const 1)) ph p
    (fun z k _ ↦ step (hh z) (e z) (fill z) k (A z) (v z))
    (fun z k _ ↦ last (hh z) (e z) (fill z) k (A z) (v z))
  refine a.mono fun z k hk ↦ ?_
  rw [advantage, start (v z) (fill z) (queries z) (scope z k hk)]

theorem reliable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (scope : Scope m q h hh K e S A) :
    Reliable m q h hh K e S A := by
  have p := ((pq.add (PolyBound.const 1)).mul ph).mul (sizes_poly pm pq ph)
  exact ⟨_, small.mul_poly p, fun z k hk w ↦
    failure_le (hh z) (v z) (e z) (fixed z) (queries z) (scope z k hk) w⟩

end Proofs.BeeKEM.Security.Live.Wide
