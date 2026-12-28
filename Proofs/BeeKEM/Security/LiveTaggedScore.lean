module

public import Proofs.BeeKEM.Security.LiveTaggedSecure
public import Proofs.BeeKEM.Security.Reliability

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory
open scoped ENNReal

namespace Family

variable {U : Type} {Ω S R : Nat → Type} [∀ z, MeasurableSpace (Ω z)]
    {F : Family U Ω S R} {A : Players U R}

noncomputable def autoRate (F : Family U Ω S R) (A : Players U R) (b : Bool) (z k : Nat) :
    ℝ≥0∞ := ENNReal.ofReal ((F.game z).automatic (F.law z) (A z) k b)

theorem excess_auto (meas : F.Observable A) (z k : Nat) (hk : 1 ≤ k) :
    F.excess A z k ≤ F.gap A z k / 2 +
      (F.autoRate A true z k + F.autoRate A false z k) / 2 := by
  have le := Game.score_le_ki (μ := F.law z) (meas z k hk false)
  rw [add_assoc] at le
  apply (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr le)).trans
  apply ENNReal.ofReal_add_le.trans
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]
  exact add_le_add le_rfl (ENNReal.div_le_div_right ENNReal.ofReal_add_le 2)

theorem Indistinguishable.excess_of_automatic (sec : F.Indistinguishable A)
    (small : ∀ b, UniformSmall (F.autoRate A b)) : UniformSmall (F.excess A) := by
  apply (sec.2.add ((small true).add (small false))).mono
  intro z k hk
  exact (excess_auto sec.1 z k hk).trans (add_le_add ENNReal.half_le_self ENNReal.half_le_self)

end Family

namespace Live.Wide.Derived

open IdealSecret SingleChallenge Batch.Path

variable {P : Nat → Suite} {bits : Nat → Nat} {m : Nat} {q h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {B : Static P bits m q}

theorem automatic_small (joint : Reliable (fun _ ↦ m) q h hh K e S (actors B) enc decode)
    (b : Bool) : UniformSmall ((family m q h hh K e S enc decode).autoRate B b) := by
  obtain ⟨f, small, bound⟩ := joint_bound joint
  refine ⟨f, small, fun z k hk ↦ ?_⟩
  rw [Family.autoRate, Game.automatic, ofReal_measureReal]
  exact le_trans (measure_mono fun _ he ↦ Or.inr he.2) (bound z k hk b)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem excess (proof :
    UniformSmall (advantage (fun _ ↦ m) q h hh K e S (actors B) enc decode) ∧
    Reliable (fun _ ↦ m) q h hh K e S (actors B) enc decode) :
    UniformSmall ((family m q h hh K e S enc decode).excess B) :=
  (certified proof).1.excess_of_automatic (automatic_small proof.2)

theorem secure_full {efficient : Static P bits m q → Prop} (proof : ∀ B, efficient B →
    UniformSmall (advantage (fun _ ↦ m) q h hh K e S (actors B) enc decode) ∧
    Reliable (fun _ ↦ m) q h hh K e S (actors B) enc decode) :
    (family m q h hh K e S enc decode).Secure efficient ∧
    ∀ B, efficient B → (executions m q h hh K e enc decode B).Correct
      (family m q h hh K e S enc decode).law ∧
      UniformSmall ((family m q h hh K e S enc decode).excess B) :=
  ⟨(secure proof).1, fun B ok ↦ ⟨(certified (proof B ok)).2, excess (proof B ok)⟩⟩

end Live.Wide.Derived
end Proofs.BeeKEM.Security
