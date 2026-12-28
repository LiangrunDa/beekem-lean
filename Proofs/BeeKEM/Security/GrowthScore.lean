module

public import Proofs.BeeKEM.Security.ConcreteGame
public import Proofs.BeeKEM.Security.PlainScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Growth

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

    {A : Actors P bits m} {B : Derived.Actors P bits m q}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

section Rates

variable (m q h hh K e S)

noncomputable def rawExcess (A : Actors P bits m) (z k : Nat) : ℝ≥0∞ :=
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  ENNReal.ofReal (D.controller.source.game.advantage
    (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))) (A z) k - 1/2)

noncomputable def flexExcess (B : Derived.Actors P bits m q)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    (z k : Nat) : ℝ≥0∞ :=
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Derived.transform (enc z) (decode z)
  ENNReal.ofReal (((D.derived f).tagged Derived.tags).game.advantage
    (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))) (Tag.compile (B z)) k - 1/2)

end Rates

theorem raw_score (proof : UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A) :
    UniformSmall (rawExcess m q h hh K e S A) := by
  obtain ⟨δ, small, joint⟩ := proof.2
  have f : UniformSmall (fun z _ ↦ δ z) := ⟨δ, small, fun _ _ _ ↦ le_rfl⟩
  apply (proof.1.add f).mono
  intro z k hk
  let D := (generate (m z) (q z) (h z) (hh z) (K z) (e z)).controller
  let bad := fun w ↦ {ω | ¬ (D.final (A z) k w ω).Correct}
  have bound := Game.guarantee (bad := bad) (D.source.measurable_accept (A z) k _ _)
    le_rfl (joint z k hk)
  exact bound.score.trans (add_le_add ENNReal.half_le_self le_rfl)

theorem flex_score (proof : UniformSmall (Derived.advantage m q h hh K e S B enc decode) ∧
    Derived.Reliable m q h hh K e S B enc decode) :
    UniformSmall (flexExcess m q h hh K e S B enc decode) := by
  obtain ⟨δ, small, joint⟩ := proof.2
  have f : UniformSmall (fun z _ ↦ δ z) := ⟨δ, small, fun _ _ _ ↦ le_rfl⟩
  apply (proof.1.add f).mono
  intro z k hk
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let g : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Derived.transform (enc z) (decode z)
  let bad := fun w ↦ {ω | ¬ (D.derivedFinal g (B z (Derived.tags ω.1)) k w ω).Correct}
  have bound : ((D.derived g).tagged Derived.tags).game.Guarantee
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z)))
      (Tag.compile (B z)) k bad (Derived.ki (hh z) (K z) (e z) (enc z) (decode z) (S z) (B z) k)
      (δ z) := by
    apply Game.guarantee
    · exact ((D.derived g).tagged Derived.tags).measurable_accept _ _ _ _
    · simp only [Game.ki, Game.outputProb, Source.compiled_run, Derived.ki,
        Derived.rate, Data.derivedEvent, diff, D, g, le_refl]
    · intro w
      simp only [Source.compiled_run]
      exact joint z k hk w
  exact bound.score.trans (add_le_add ENNReal.half_le_self le_rfl)

end Proofs.BeeKEM.Security.Live.Wide.Growth
