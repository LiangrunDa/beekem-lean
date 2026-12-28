module

public import Proofs.BeeKEM.Security.DualCorrect
public import Proofs.BeeKEM.Security.PathLimits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Dual

open MeasureTheory Batch.Path IdealSecret
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

noncomputable def protocol :=
  Concurrent.protocol (fun z ↦ generate (K z) (e z)) (fun z ↦ draws (S z))

variable {A : Players Bool P bits} {ε : Nat → ℝ≥0∞}

def Consistent : Prop := ∀ z, Two.Consistent (S z) (K z)

def Fixed (ε : Nat → ℝ≥0∞) : Prop :=
  ∀ z, FixedMessageCorrect (P z) (OneSession.Joint.actualLaw (S z).pairs (S z).coins) (ε z)

def Scoped (A : Players Bool P bits) : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z), Allowed (K z) (e z) k (A z) x

def Tests (fill : ∀ z, (P z).SK) (A : Players Bool P bits) : Prop :=
  ∀ u,
    let B := fun z k ↦ delivery (K z) (e z) (fill z) (A z) k u
    let L := fun z ↦ (source (S z)).withPrefix (bits z) (index u + 1)
    UniformSmall (fun z k ↦ (B z k).hk Two.width (L z)) ∧
    UniformSmall (fun z k ↦ (B z k).se Two.width (L z)) ∧
    UniformSmall (fun z k ↦ (B z k).outGap Two.width (L z))

variable {K e S} {fill : ∀ z, (P z).SK} {q : Nat → Nat}

theorem confidential (v : Consistent K S) (lim : ∀ z, Game.QueryBound (A z) (q z))
    (many : Scoped K e S A) (sec : Tests K e S fill A) :
    (protocol K e S).experiment.Indistinguishable A := by
  have term (u : Bool) : UniformSmall (fun z k ↦
      ENNReal.ofReal (expense (S z) (K z) (e z) (fill z) (A z) k u)) := by
    obtain ⟨lh, le, lo⟩ := sec u
    exact small_expense (fun z k ↦ delivery (K z) (e z) (fill z) (A z) k u)
      (fun _ ↦ Two.width) (fun z ↦ (source (S z)).withPrefix (bits z) (index u + 1))
      (PolyBound.const 2) lh le lo
  refine ⟨(protocol K e S).observable A, ((term false).add (term true)).mono ?_⟩
  intro z k hk
  exact (ENNReal.ofReal_le_ofReal (bound (fill z) (v z) (lim z) (many z k hk))).trans
    ENNReal.ofReal_add_le

theorem correct_family (v : Consistent K S) (fixed : Fixed S ε) (small : Negligible ε)
    (many : Scoped K e S A) :
    ((protocol K e S).runs A).Correct (protocol K e S).experiment.law := by
  refine ⟨inferInstance, (protocol K e S).observable_runs A, _,
    small.mul_poly (PolyBound.const 4), ?_⟩
  intro z k hk b
  have fail := failure_le (v z) (fixed z) (many z k hk) (fun _ ↦ b)
  simp only [Nat.cast_ofNat]
  exact le_trans (measure_mono (fun _ h ↦ Or.inl h)) fail

theorem main (v : Consistent K S) (fixed : Fixed S ε) (small : Negligible ε)
    {efficient : Players Bool P bits → Prop}
    (hyp : ∀ A, efficient A → ∃ q : Nat → Nat, ∃ fill, (∀ z, Game.QueryBound (A z) (q z)) ∧
      Scoped K e S A ∧ Tests K e S fill A) :
    (protocol K e S).experiment.Secure efficient ∧
      ∀ A, efficient A → ((protocol K e S).runs A).Correct (protocol K e S).experiment.law := by
  constructor
  · intro B h
    obtain ⟨_, _, lim, many, sec⟩ := hyp B h
    exact confidential v lim many sec
  · intro B h
    obtain ⟨_, _, _, many, _⟩ := hyp B h
    exact correct_family v fixed small many

theorem choices (v : Consistent K S) (fixed : Fixed S ε) (small : Negligible ε)
    (f g j : ∀ z, Fork.Judge (P z) (bits z))
    (sec : Tests K e S fill (fun z ↦ Fork.adaptive (Fork.choices (f z) (g z) (j z)))) :
    let B := fun z ↦ Fork.adaptive (Fork.choices (f z) (g z) (j z))
    (protocol K e S).experiment.Indistinguishable B ∧
      ((protocol K e S).runs B).Correct (protocol K e S).experiment.law := by
  have many : Scoped K e S (fun z ↦ Fork.adaptive (Fork.choices (f z) (g z) (j z))) :=
    fun z k _ ↦ ae_of_all _ (choices_allowed _ _ k (f z) (g z) (j z))
  exact ⟨confidential (q := fun _ ↦ 9) v (fun z ↦ Fork.choices_bound _ _ _) many sec,
    correct_family v fixed small many⟩

end Proofs.BeeKEM.Security.Live.Dual
