module

public import Proofs.BeeKEM.PPT.Scalar.KeyLaw

@[expose] public section

noncomputable section

namespace BeeKEMVariants.UniformEntry

open Finset MeasureTheory Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators ENNReal

section Tables

variable {N : ℕ} {X Y Z : Type}

private abbrev Tables (N : ℕ) (X Y Z : Type) := (Fin N → X) × (Fin N → Y) × (Fin N → Z)

private def exchange (i e : Fin N) (p : (X × Y × Z) × Tables N X Y Z) :
    (X × Y × Z) × Tables N X Y Z :=
  ((p.2.1 i, p.2.2.1 e, p.2.2.2 e),
   Function.update p.2.1 i p.1.1, Function.update p.2.2.1 e p.1.2.1,
   Function.update p.2.2.2 e p.1.2.2)

private theorem twice (i e : Fin N) (p : (X × Y × Z) × Tables N X Y Z) :
    exchange i e (exchange i e p) = p := by
  simp [exchange, Function.update_idem]

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem exchange_three (i e : Fin N)
    (g : X → Y → Z → (Fin N → X) → (Fin N → Y) → (Fin N → Z) → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, 𝔼 a, 𝔼 b, 𝔼 c,
      g (a i) (b e) (c e) (Function.update a i x) (Function.update b e y)
        (Function.update c e z)) =
      𝔼 x, 𝔼 y, 𝔼 z, 𝔼 a, 𝔼 b, 𝔼 c, g x y z a b c := by
  let τ : Equiv.Perm ((X × Y × Z) × Tables N X Y Z) :=
    ⟨exchange i e, exchange i e, twice i e, twice i e⟩
  let f := fun p : (X × Y × Z) × Tables N X Y Z ↦
    g p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
  have eq := Fintype.expect_equiv τ (fun p ↦ f (τ p)) f (fun _ ↦ rfl)
  simp only [Tables, uniform_product] at eq
  exact eq

theorem replace_three [Nonempty X] [Nonempty Y] [Nonempty Z] (i e : Fin N)
    (f : (Fin N → X) → (Fin N → Y) → (Fin N → Z) → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, f a b c) =
      𝔼 x, 𝔼 y, 𝔼 z, 𝔼 a, 𝔼 b, 𝔼 c,
        f (Function.update a i x) (Function.update b e y) (Function.update c e z) := by
  simpa only [Fintype.expect_const] using
    (exchange_three i e (fun (_ : X) (_ : Y) (_ : Z) ↦ f)).symm

end Tables

private theorem rate_via {A B : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    {μ : Measure A} {ν : Measure B} {g : A → B} (law : MeasurePreserving g μ ν)
    (atom : ∀ a, μ {a} = 1 / (Fintype.card A : ℝ≥0∞)) (test : B → Bool) :
    ν.real {b | test b = true} = 𝔼 a, if test (g a) then (1 : ℝ) else 0 := by
  have eq : g ⁻¹' {b | test b = true} =
      (↑(univ.filter fun a ↦ test (g a) = true) : Set A) := by
    ext a
    simp
  rw [← law.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    eq, measureReal_def, ← sum_measure_singleton, Fintype.expect_eq_sum_div_card]
  simp [atom, nsmul_eq_mul, div_eq_mul_inv]

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)

abbrev Seed := Bits (S.pairs z).length

def entry (mode : Bool) (x y : Seed S z) (u : Bits (bits z)) : Input (P z) :=
  challenge mode ((KeyLaw.generate S z x, KeyLaw.generate S z y), (S.key z).symm u)

theorem entry_fields (mode : Bool) (x y : Seed S z) (u : Bits (bits z)) :
    let v := entry S z mode x y u
    (v.focus, v.recipient, S.key z v.tested) =
      ((KeyLaw.generate S z x).1, (KeyLaw.generate S z y).1,
        if mode then S.key z ((P z).share (KeyLaw.generate S z y).1
          (KeyLaw.generate S z x).2) else u) := by
  cases mode <;> simp [entry, challenge]

def rate (mode : Bool) (f : Input (P z) → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, 𝔼 u, f (entry S z mode x y u)

theorem rate_splice {N : ℕ} (i e : Fin N) (mode : Bool)
    (test : Input (P z) → (Fin N → Seed S z) → (Fin N → Seed S z) →
      (Fin N → Bits (bits z)) → ℝ) :
    rate S z mode (fun v ↦ 𝔼 a, 𝔼 b, 𝔼 c, test v a b c) =
      𝔼 x, 𝔼 y, 𝔼 u, 𝔼 a, 𝔼 b, 𝔼 c,
        test (entry S z mode (a i) (b e) (c e))
          (Function.update a i x) (Function.update b e y) (Function.update c e u) :=
  (exchange_three i e (fun x y u ↦ test (entry S z mode x y u))).symm

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

private theorem seed_law :
    MeasurePreserving
      (Prod.map (Prod.map (KeyLaw.generate S z) (KeyLaw.generate S z)) (S.key z).symm)
      (((uniform (S.pairs z).length).prod (uniform (S.pairs z).length)).prod (uniform (bits z)))
      (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys) := by
  have gen : MeasurePreserving (KeyLaw.generate S z)
      (uniform (S.pairs z).length) (S.S z).pairs := Setup.exact_distribution _
  have key : MeasurePreserving (S.key z).symm
      (uniform (bits z)) (S.S z).keys := Setup.exact_distribution (S.keys z)
  exact (gen.prod gen).prod key

variable [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] [∀ z, MeasurableSingletonClass (P z).DK]

theorem atomic_accept (c : Atomic.Key (P z)) (mode : Bool) :
    (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys).real
      {w | (c (challenge mode w)).value = true} =
    rate S z mode (fun v ↦ if (c v).value then 1 else 0) := by
  let : Countable (P z).SK := (S.e z).injective.countable
  let : Countable (P z).DK := (S.key z).injective.countable
  refine (rate_via (seed_law S z) ?_ (fun w ↦ (c (challenge mode w)).value)).trans ?_
  · rintro ⟨⟨x, y⟩, u⟩
    rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.prod_prod]
    simp [uniform_singleton, one_div, ENNReal.mul_inv]
  · simp only [uniform_product]
    rfl

theorem atomic_keyGap (c : Atomic.Key (P z)) :
    Atomic.keyGap (S.S z).pairs (S.S z).keys c =
      |rate S z true (fun v ↦ if (c v).value then 1 else 0) -
       rate S z false (fun v ↦ if (c v).value then 1 else 0)| := by
  rw [Atomic.keyGap, Atomic.gap, atomic_accept, atomic_accept]

def localScore (p : RandomBits.Program (Atomic.Key (P z))) (v : Input (P z)) : ℝ :=
  𝔼 t : Bits p.width, if p.run (fun c y ↦ (c y).value) (t, v) then 1 else 0

theorem program_accept (p : RandomBits.Program (Atomic.Key (P z))) (mode : Bool) :
    ((uniform p.width).prod (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys)).real
      {w | p.run (fun c y ↦ (c (challenge mode y)).value) w = true} =
    rate S z mode (localScore z p) := by
  let : Countable (P z).SK := (S.e z).injective.countable
  let : Countable (P z).DK := (S.key z).injective.countable
  let law := (MeasurePreserving.id (uniform p.width)).prod (seed_law S z)
  refine (rate_via law ?_ (p.run (fun c y ↦ (c (challenge mode y)).value))).trans ?_
  · rintro ⟨t, ⟨x, y⟩, u⟩
    rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [uniform_singleton, one_div, ENNReal.mul_inv]
  · rw [uniform_product, expect_comm]
    simp only [uniform_product]
    refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦
      expect_congr rfl fun u _ ↦ expect_congr rfl fun t _ ↦ ?_
    cases h : (p.read t).value <;>
      simp only [RandomBits.Program.run, Prod.map_apply, id_eq, entry, h]

theorem program_keyGap (p : RandomBits.Program (Atomic.Key (P z))) :
    RandomBits.keyGap (S.S z).pairs (S.S z).keys p =
      |rate S z true (localScore z p) - rate S z false (localScore z p)| := by
  rw [RandomBits.keyGap, RandomBits.Program.gap, Atomic.gap, program_accept, program_accept]

theorem encoded_accept (E : PPT.KeyEncoding P) (mode : Bool) (test : PPT.Word → PMF Bool) :
    ((PPT.keyLaw S E mode z).bind test true).toReal =
      rate S z mode (fun v ↦ (test (E z v) true).toReal) := by
  rw [KeyLaw.original_law, KeyLaw.external, uniform_product]
  rfl

end BeeKEMVariants.UniformEntry
