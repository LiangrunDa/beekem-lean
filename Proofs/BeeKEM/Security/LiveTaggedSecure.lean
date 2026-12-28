module

public import Proofs.BeeKEM.Security.LiveTaggedFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat} {m : Nat} {q h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {B : Static P bits m q} {A : Selected P bits m q}

theorem joint_bound (joint : Reliable (fun _ ↦ m) q h hh K e S (actors B) enc decode) :
    let F := family m q h hh K e S enc decode
    let X := executions m q h hh K e enc decode B
    ∃ f, Negligible f ∧ ∀ z k, 1 ≤ k → ∀ b, F.law z {ω | ¬ (X z k b ω).Correct ∨
      ((F.game z).run (B z) k (fun _ ↦ b) ω).autoWin = true} ≤ f z := by
  obtain ⟨f, small, bound⟩ := joint
  refine ⟨f, small, fun z k hk b ↦ ?_⟩
  simp only [family, Family.ofSource, execution_eq, run_eq]
  exact bound z k hk (fun _ ↦ b)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem correct (joint : Reliable (fun _ ↦ m) q h hh K e S (actors B) enc decode) :
    (executions m q h hh K e enc decode B).Correct (family m q h hh K e S enc decode).law := by
  obtain ⟨f, small, bound⟩ := joint_bound joint
  refine ⟨(family m q h hh K e S enc decode).prob,
    fun z k _ ↦ measurable_failure m q h hh K e enc decode B z k, f, small, ?_⟩
  exact fun z k hk b ↦ le_trans (measure_mono (fun _ bad ↦ Or.inl bad)) (bound z k hk b)

theorem certified (proof :
    UniformSmall (advantage (fun _ ↦ m) q h hh K e S (actors B) enc decode) ∧
    Reliable (fun _ ↦ m) q h hh K e S (actors B) enc decode) :
    (family m q h hh K e S enc decode).Indistinguishable B ∧
    (executions m q h hh K e enc decode B).Correct (family m q h hh K e S enc decode).law :=
  ⟨(indistinguishable_iff m q h hh K e S enc decode B).mpr proof.1, correct proof.2⟩

theorem compiled (proof :
    UniformSmall (advantage (fun _ ↦ m) q h hh K e S A enc decode) ∧
    Reliable (fun _ ↦ m) q h hh K e S A enc decode) :
    (family m q h hh K e S enc decode).Indistinguishable (plays A) ∧
    (executions m q h hh K e enc decode (plays A)).Correct
      (family m q h hh K e S enc decode).law := by
  apply certified
  rw [actors_plays]
  exact proof

theorem secure {efficient : Static P bits m q → Prop} (proof : ∀ B, efficient B →
    UniformSmall (advantage (fun _ ↦ m) q h hh K e S (actors B) enc decode) ∧
    Reliable (fun _ ↦ m) q h hh K e S (actors B) enc decode) :
    (family m q h hh K e S enc decode).Secure efficient ∧
    ∀ B, efficient B → (executions m q h hh K e enc decode B).Correct
      (family m q h hh K e S enc decode).law :=
  ⟨fun B ok ↦ (certified (proof B ok)).1, fun B ok ↦ (certified (proof B ok)).2⟩

theorem secure_selected {efficient : Selected P bits m q → Prop} (proof : ∀ A, efficient A →
    UniformSmall (advantage (fun _ ↦ m) q h hh K e S A enc decode) ∧
    Reliable (fun _ ↦ m) q h hh K e S A enc decode) :
    (family m q h hh K e S enc decode).Secure (fun B ↦ efficient (actors B)) ∧
    ∀ B, efficient (actors B) → (executions m q h hh K e enc decode B).Correct
      (family m q h hh K e S enc decode).law :=
  secure (efficient := fun B ↦ efficient (actors B)) fun B ok ↦ proof (actors B) ok

end Proofs.BeeKEM.Security.Live.Wide.Derived
