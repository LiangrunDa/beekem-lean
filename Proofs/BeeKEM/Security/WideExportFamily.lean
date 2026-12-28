module

public import Proofs.BeeKEM.Security.WideExportFinite
public import Proofs.BeeKEM.Security.WideLinearFamily
public import Proofs.BeeKEM.Security.WideCorrectDerived

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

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

abbrev Actors (P : Nat → Suite) (bits m q : Nat → Nat) :=
  ∀ z, Tagged (P z) (bits z) (m z) (q z)

def Scope (A : Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
    Height (hh z) (K z) (e z) (A z (tags x)) k x

variable (fill : ∀ z, (P z).SK) (A : Actors P bits m q)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)

def rowPlans :
    Linear.Plans P (Randomness P bits m q h) bits h (sizes m q h) (budget q) :=
  fun z k ↦ rowTest (hh z) (e z) (fill z) k (A z) (enc z) (decode z)

def rootPlans :
    Linear.Finals P (Randomness P bits m q h) bits h (sizes m q h) (budget q) :=
  fun z k ↦ rootTest (hh z) (e z) (fill z) k (A z) (enc z)

noncomputable def advantage (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (ki (hh z) (K z) (e z) (enc z) (decode z) (S z) (A z) k)

def Reliable : Prop :=
  ∃ f, Negligible f ∧ ∀ z k, 1 ≤ k → ∀ w,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let g : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) := transform (enc z) (decode z)
    law (draws (S z) (m z) (q z) (h z)) (uniform (bits z)) {ω |
      ¬ (D.derivedFinal g (A z (tags ω.1)) k w ω).Correct ∨
      ((D.derived g).game.run (A z (tags ω.1)) k w ω).autoWin = true} ≤ f z

variable {m q h hh K e S fill A enc decode} {ε : Nat → ℝ≥0∞}

theorem confidential (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (scope : Scope m q h hh K e S A)
    (tests : Export.Small (rowPlans m q h hh e fill A enc decode) (rootPlans m q h hh e fill A enc)
      (inputs m q h S bits) enc) :
    UniformSmall (advantage m q h hh K e S A enc decode) := by
  let p : Linear.Rates := fun z k ↦ prob (hh z) (e z) (fill z) k (A z) (enc z) (S z)
  have a := tests.reduce (pq.add (PolyBound.const 1)) ph p
    (fun z k _ ↦ row_step (hh z) (e z) (fill z) k (A z) (enc z) (parse z) (v z))
    (fun z k _ ↦ terminal_sum (hh z) (e z) (fill z) k (A z) (enc z) (v z) (queries z))
  refine a.mono fun z k hk ↦ ?_
  rw [advantage, start (parse z) (fill z) (queries z) (v z) (scope z k hk)]

theorem reliable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (scope : Scope m q h hh K e S A) :
    Reliable m q h hh K e S A enc decode := by
  have p := ((pq.add (PolyBound.const 1)).mul ph).mul (sizes_poly pm pq ph)
  refine ⟨_, small.mul_poly p, fun z k hk w ↦ ?_⟩
  exact derived_failure_le (hh z) (v z) (e z) (fixed z) (transform (enc z) (decode z))
    (fun x ↦ A z (tags x)) (fun x ↦ queries z (tags x)) (scope z k hk) w

theorem reliable_of_queries (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) ≤ h z) :
    Reliable m q h hh K e S A enc decode := by
  have p := ((pq.add (PolyBound.const 1)).mul ph).mul (sizes_poly pm pq ph)
  refine ⟨_, small.mul_poly p, fun z k _ w ↦ ?_⟩
  exact derived_failure_of_queries (hh z) (v z) (e z) (fixed z) (transform (enc z) (decode z))
    (fun x ↦ A z (tags x)) (fun x ↦ queries z (tags x)) (room z) k w

theorem of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (scope : Scope m q h hh K e S A)
    (tests : Export.Small (rowPlans m q h hh e fill A enc decode) (rootPlans m q h hh e fill A enc)
      (inputs m q h S bits) enc) :
    UniformSmall (advantage m q h hh K e S A enc decode) ∧
      Reliable m q h hh K e S A enc decode :=
  ⟨confidential parse v pq ph queries scope tests, reliable v pm pq ph fixed small queries scope⟩

end Proofs.BeeKEM.Security.Live.Wide.Derived
