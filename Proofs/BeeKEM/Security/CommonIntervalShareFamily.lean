module

public import Proofs.BeeKEM.Security.CommonIntervalShare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Template

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Compile (Catalog Schedule)
open Compile.TemplateCode (Templates catalog)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q h a b d L w : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {use : Schedule m} {p : Residual.Rules m}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}
    {C : Catalog m q w} {F : Templates m q L w}

abbrev Property (m : Nat → Nat) := ∀ z : Nat, Nat → Transcript (User (m z)) → Prop

noncomputable def exceptions (ok : Property m) (p : Residual.Rules m)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q) : Residual.Amount :=
  fun z k ↦ (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
    (Mass.event (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun x ↦ A z (Derived.tags x)) k (fun t ↦ p z k (Mass.positive t) = true ∧
        ¬ ok z k (Mass.positive t)) false)

def Typical (ok : Property m) (p : Residual.Rules m)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q) : Prop :=
  UniformSmall (magnitude (exceptions ok p hh K e f S A)) ∧
  UniformSmall (magnitude (Sample.increase p hh K e f S A))

variable {ok : Property m}

theorem typical_all :
    Typical ok (Sample.unrestricted m) hh K e f S A ↔
      UniformSmall (magnitude (exceptions ok (Sample.unrestricted m) hh K e f S A)) := by
  refine ⟨And.left, fun small ↦ ⟨small, small.mono ?_⟩⟩
  intro z k _
  simp [Sample.increase, magnitude, Sample.unrestricted, Sample.drift, diff,
    Mass.active, Mass.event, Mass.any]

theorem Typical.of_rare (good : Sample.Rare C use p hh K e f S A a)
    (impl : ∀ z k t, ¬ Sample.scarce (C z k) k (use z k) t (a z) → ok z k t) :
    Typical ok p hh K e f S A := by
  refine ⟨good.1.mono fun z k _ ↦ ENNReal.ofReal_le_ofReal ?_, good.2⟩
  simp only [exceptions, Sample.densityLoss, Sample.low, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono fun _ hit ↦ ⟨hit.1, of_not_not fun dense ↦ hit.2 (impl z k _ dense)⟩

theorem Typical.rare (good : Typical ok p hh K e f S A)
    (impl : ∀ z k t, ok z k t → ¬ Sample.scarce (C z k) k (use z k) t (a z)) :
    Sample.Rare C use p hh K e f S A a := by
  refine ⟨good.1.mono fun z k _ ↦ ENNReal.ofReal_le_ofReal ?_, good.2⟩
  simp only [exceptions, Sample.densityLoss, Sample.low, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono fun _ hit ↦ ⟨hit.1, fun holds ↦ impl z k _ holds hit.2⟩

def proportion (F : Templates m q L w) (use : Schedule m) (b d : Nat → Nat) : Property m :=
  fun z k t ↦ (F z k).Share k (use z k) t (b z) (d z)

def one (F : Templates m q L w) (use : Schedule m) (d : Nat → Nat) : Property m :=
  fun z k t ↦ (F z k).Supports k (use z k) t (d z)

theorem rare_of_share (good : Typical (proportion F use b d) p hh K e f S A) :
    Sample.Rare (catalog F) use p hh K e f S A (fun z ↦ b z * 2^(d z)) :=
  good.rare fun _ _ _ share ↦ Share.dense share

theorem rare_of_one (good : Typical (one F use d) p hh K e f S A) :
    Sample.Rare (catalog F) use p hh K e f S A (fun z ↦ L z * 2^(d z)) :=
  good.rare fun _ _ _ hit ↦ Supports.not_scarce hit

theorem rare_iff_share (wires : ∀ z k, (F z k).Wired)
    (classOf : Derived.Actors P bits m q → Prop) :
    (∃ a, (∀ z, 0 < a z) ∧ PolyBound a ∧ ∀ A, classOf A →
      Sample.Rare (catalog F) use p hh K e f S A a) ↔
    (∃ b d, (∀ z, 0 < b z) ∧ PolyBound b ∧ Cover.Logarithmic d ∧ ∀ A, classOf A →
      Typical (proportion F use b d) p hh K e f S A) := by
  constructor
  · rintro ⟨a, pos, pa, rare⟩
    have pb := (PolyBound.const 2).mul pa
    refine ⟨_, _, fun z ↦ Nat.mul_pos (by decide) (pos z), pb, Pins.logarithmic pb,
      fun A ok ↦ Typical.of_rare (rare A ok) ?_⟩
    exact fun z k _ dense ↦ (wires z k).share dense
  · rintro ⟨b, d, pos, pb, log, typical⟩
    exact ⟨_, fun z ↦ Nat.mul_pos (pos z) (Nat.pow_pos (by decide)),
      pb.mul (Cover.log_iff.mp log), fun A ok ↦ rare_of_share (typical A ok)⟩

theorem rare_iff_one (wires : ∀ z k, (F z k).Wired) (pl : PolyBound L)
    (classOf : Derived.Actors P bits m q → Prop) :
    (∃ a, (∀ z, 0 < a z) ∧ PolyBound a ∧ ∀ A, classOf A →
      Sample.Rare (catalog F) use p hh K e f S A a) ↔
    (∃ d, Cover.Logarithmic d ∧ ∀ A, classOf A →
      Typical (one F use d) p hh K e f S A) := by
  constructor
  · rintro ⟨a, _, pa, rare⟩
    exact ⟨_, Pins.logarithmic pa, fun A ok ↦ Typical.of_rare (rare A ok)
      fun z k _ dense ↦ (wires z k).supports dense⟩
  · rintro ⟨d, log, typical⟩
    have pos (z : Nat) : 0 < L z := (Nat.zero_le _).trans_lt (F z 0).fallback.isLt
    exact ⟨_, fun z ↦ Nat.mul_pos (pos z) (Nat.pow_pos (by decide)),
      pl.mul (Cover.log_iff.mp log), fun A ok ↦ rare_of_one (typical A ok)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Template
