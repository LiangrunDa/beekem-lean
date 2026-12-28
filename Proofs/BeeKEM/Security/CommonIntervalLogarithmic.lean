module

public import Proofs.BeeKEM.Security.CommonIntervalInverse
public import Proofs.BeeKEM.Security.CommonIntervalRare
public import Proofs.BeeKEM.Security.CoverFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Compile (Schedule)
open Compile.TemplateCode (catalog)
open Residual (magnitude)

def pinBudget (a : Nat) : Nat := Nat.log 2 (a^3)

theorem logarithmic {a : Nat → Nat} (pa : PolyBound a) :
    Cover.Logarithmic (fun z ↦ pinBudget (a z)) := by
  obtain ⟨c, N, le⟩ := pa
  refine ⟨c*3, N, fun z ok ↦ Nat.log_monotone ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (le z ok) _

section Finite

variable {m q k d a : Nat} {use : Access m} {t : Transcript (User m)}

def TooMany (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) (d : Nat) :
    Prop := clear q use k t = false ∨ d < requiredBits q use k t

theorem within_iff : ¬ TooMany q use k t d ↔
    clear q use k t = true ∧ requiredBits q use k t ≤ d := by
  simp [TooMany]

theorem dense_within
    (dense : ¬ Sample.scarce (Template.unrestricted m q).menu k use t a) :
    ¬ TooMany q use k t (pinBudget a) :=
  within_iff.mpr ⟨(inverse_cube dense).1, Nat.le_log_of_pow_le (by decide) (inverse_cube dense).2⟩

theorem tooMany_missing (many : TooMany q use k t (pinBudget a)) : Missing q use k t a := by
  rw [← scarce_iff_missing]
  exact of_not_not fun dense ↦ dense_within dense many

theorem missing_tooMany (miss : Missing q use k t (2^d)) : TooMany q use k t d := by
  by_contra good
  obtain ⟨pass, few⟩ := within_iff.mp good
  exact not_scarce_of_width pass few ((scarce_iff_missing ..).mpr miss)

end Finite

variable {P : Nat → Suite} {bits m q h a d : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {use : Schedule m} {p : Residual.Rules m}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

noncomputable def shortage (use : Schedule m) (p : Residual.Rules m)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q)
    (d : Nat → Nat) : Residual.Amount :=
  fun z k ↦ (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
    (Mass.event (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun x ↦ A z (Derived.tags x)) k (fun t ↦ p z k (Mass.positive t) = true ∧
        TooMany (q z) (use z k) k t (d z)) false)

theorem shortage_of_loss (small : UniformSmall (magnitude (loss use p hh K e f S A a))) :
    UniformSmall (magnitude (shortage use p hh K e f S A (fun z ↦ pinBudget (a z)))) := by
  refine small.mono fun z k _ ↦ ENNReal.ofReal_le_ofReal ?_
  simp only [shortage, loss, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono fun _ hit ↦ ⟨hit.1, tooMany_missing hit.2⟩

theorem loss_of_shortage (small : UniformSmall (magnitude (shortage use p hh K e f S A d))) :
    UniformSmall (magnitude (loss use p hh K e f S A (fun z ↦ 2^(d z)))) := by
  refine small.mono fun z k _ ↦ ENNReal.ofReal_le_ofReal ?_
  simp only [shortage, loss, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono fun _ hit ↦ ⟨hit.1, missing_tooMany hit.2⟩

theorem rare_iff_log :
    (∃ a, (∀ z, 0 < a z) ∧ PolyBound a ∧
      Sample.Rare (catalog (Compile.TemplateCode.independent m q)) use p hh K e f S A a) ↔
    (∃ d, Cover.Logarithmic d ∧ UniformSmall (magnitude (shortage use p hh K e f S A d))) ∧
      UniformSmall (magnitude (Sample.increase p hh K e f S A)) := by
  constructor
  · rintro ⟨a, _, pa, rare⟩
    obtain ⟨low, drift⟩ := rare_iff.mp rare
    exact ⟨⟨_, logarithmic pa, shortage_of_loss low⟩, drift⟩
  · rintro ⟨⟨d, log, low⟩, drift⟩
    exact ⟨_, fun _ ↦ Nat.pow_pos (by decide), Cover.log_iff.mp log,
      rare_iff.mpr ⟨loss_of_shortage low, drift⟩⟩

theorem rare_all_iff_log :
    (∃ a, (∀ z, 0 < a z) ∧ PolyBound a ∧ Sample.Rare
      (catalog (Compile.TemplateCode.independent m q)) use (Sample.unrestricted m) hh K e f S A a) ↔
    ∃ d, Cover.Logarithmic d ∧ UniformSmall (magnitude
      (shortage use (Sample.unrestricted m) hh K e f S A d)) := by
  constructor
  · rintro ⟨a, _, pa, rare⟩
    exact ⟨_, logarithmic pa, shortage_of_loss (rare_all_iff.mp rare)⟩
  · rintro ⟨d, log, low⟩
    exact ⟨_, fun _ ↦ Nat.pow_pos (by decide), Cover.log_iff.mp log,
      rare_all_iff.mpr (loss_of_shortage low)⟩

theorem rare_class_iff_log (classOf : Derived.Actors P bits m q → Prop) :
    (∃ a, (∀ z, 0 < a z) ∧ PolyBound a ∧ ∀ A, classOf A →
      Sample.Rare (catalog (Compile.TemplateCode.independent m q)) use p hh K e f S A a) ↔
    ∃ d, Cover.Logarithmic d ∧ ∀ A, classOf A →
      UniformSmall (magnitude (shortage use p hh K e f S A d)) ∧
      UniformSmall (magnitude (Sample.increase p hh K e f S A)) := by
  constructor
  · rintro ⟨a, _, pa, rare⟩
    refine ⟨_, logarithmic pa, fun A ok ↦ ?_⟩
    obtain ⟨low, drift⟩ := rare_iff.mp (rare A ok)
    exact ⟨shortage_of_loss low, drift⟩
  · rintro ⟨d, log, small⟩
    refine ⟨_, fun _ ↦ Nat.pow_pos (by decide), Cover.log_iff.mp log, fun A ok ↦ ?_⟩
    exact rare_iff.mpr ⟨loss_of_shortage (small A ok).1, (small A ok).2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
