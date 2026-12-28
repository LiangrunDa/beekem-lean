module

public import Proofs.BeeKEM.Security.CommonIntervalFactor
public import Proofs.BeeKEM.Security.CommonCostTemplateFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path

section Finite

variable {m q n h w : Nat} {P : Suite}

theorem Sample.scarce_positive (C : Menu m q w) (k : Nat) (use : Access m)
    (t : Transcript (User m)) (a : Nat) :
    Sample.scarce C k use (Mass.positive t) a ↔ Sample.scarce C k use t a := Iff.rfl

def Pins.Missing (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) (a : Nat) :
    Prop :=
  clear q use k t = false ∨ a * (Pins.localChoices q use k t).card < 2^(Pins.touched q t.log).card

theorem Pins.scarce_iff_missing (q : Nat) (use : Access m) (k : Nat)
    (t : Transcript (User m)) (a : Nat) :
    Sample.scarce (Template.unrestricted m q).menu k use t a ↔ Pins.Missing q use k t a := by
  rw [← not_not (a := Sample.scarce _ _ _ _ _), Pins.not_scarce_iff_local]
  simp only [Pins.Missing, not_and_or, Bool.not_eq_true, not_le]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem Pins.low_eq (k : Nat) (use : Access m) (p : Residual.Rule m) (hh : 0 < h)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (S : Sources P Unit) (A : Derived.Tagged P n m q) (a : Nat) :
    Sample.low (Template.unrestricted m q).menu k use p hh K e f S A a =
      (law (draws S m q h) (uniform n)).real (Mass.event (generate m q h hh K e) f
        (fun x ↦ A (Derived.tags x)) k (fun t ↦ p (Mass.positive t) = true ∧
          Pins.Missing q use k t a) false) := by
  simp only [Sample.low, Sample.scarce_positive, Pins.scarce_iff_missing]

theorem Sample.low_zero (C : Menu m q w) (k : Nat) (use : Access m) (p : Residual.Rule m)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (S : Sources P Unit) (A : Derived.Tagged P n m q) (a : Nat)
    (dense : ∀ᵐ x ∂draws S m q h, ∀ y,
      let D := generate m q h hh K e
      let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
      p (Mass.positive t) = true → ¬ Sample.scarce C k use t a) :
    Sample.low C k use p hh K e f S A a = 0 := by
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  rw [Sample.low, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  exact (fst.quasiMeasurePreserving.ae dense).mono fun ω h hit ↦
    h ω.2 hit.1 ((Sample.scarce_positive ..).mp hit.2)

end Finite

open Compile (Catalog Schedule)
open Compile.TemplateCode (catalog)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q h w a d : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {use : Schedule m} {p : Residual.Rules m}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {C : Catalog m q w}

namespace Pins

noncomputable def loss (use : Schedule m) (p : Residual.Rules m)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q)
    (a : Nat → Nat) : Residual.Amount :=
  fun z k ↦ (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
    (Mass.event (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun x ↦ A z (Derived.tags x)) k (fun t ↦ p z k (Mass.positive t) = true ∧
        Missing (q z) (use z k) k t (a z)) false)

theorem density_eq_loss :
    Sample.densityLoss (catalog (Compile.TemplateCode.independent m q)) use p hh K e f S A a =
      loss use p hh K e f S A a := by
  funext z k
  exact low_eq ..

theorem rare_iff :
    Sample.Rare (catalog (Compile.TemplateCode.independent m q)) use p hh K e f S A a ↔
      UniformSmall (magnitude (loss use p hh K e f S A a)) ∧
      UniformSmall (magnitude (Sample.increase p hh K e f S A)) := by
  rw [Sample.Rare, density_eq_loss]

theorem rare_all_iff :
    Sample.Rare (catalog (Compile.TemplateCode.independent m q)) use (Sample.unrestricted m) hh K e f S A a ↔
      UniformSmall (magnitude (loss use (Sample.unrestricted m) hh K e f S A a)) := by
  rw [Sample.rare_all, density_eq_loss]

end Pins

theorem Sample.rare_of_dense
    (dense : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
      let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
      let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
        (fun _ ↦ false) (x,y))
      ¬ Sample.scarce (C z k) k (use z k) t (a z)) :
    Sample.Rare C use (Sample.unrestricted m) hh K e f S A a := by
  rw [Sample.rare_all]
  refine ⟨_, Negligible.zero, ?_⟩
  intro z k pos
  have zero : Sample.densityLoss C use (Sample.unrestricted m) hh K e f S A a z k = 0 :=
    Sample.low_zero _ _ _ _ _ _ _ _ _ _ _ ((dense z k pos).mono fun _ ok y _ ↦ ok y)
  simp [magnitude, zero]

theorem Pins.rare_of_width
    (wide : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
      let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
      let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
        (fun _ ↦ false) (x,y))
      clear (q z) (use z k) k t = true ∧ Pins.requiredBits (q z) (use z k) k t ≤ d z) :
    Sample.Rare (catalog (Compile.TemplateCode.independent m q)) use (Sample.unrestricted m) hh K e f S A
      (fun z ↦ 2^(d z)) :=
  Sample.rare_of_dense (C := catalog (Compile.TemplateCode.independent m q)) (use := use)
    (hh := hh) (K := K) (e := e) (f := f) (S := S) (A := A) (a := fun z ↦ 2^(d z))
    fun z k hk ↦ (wide z k hk).mono fun _ ok y ↦
      Pins.not_scarce_of_width (ok y).1 (ok y).2

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
