module

public import Proofs.BeeKEM.Security.SingleChallenge
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

namespace Proofs.BeeKEM.Security.IdealSecret

open MeasureTheory SingleChallenge
open scoped ENNReal

variable {Ω K : Type} {n j : Nat}

abbrev Bits (n : Nat) := Fin n → Bool

noncomputable def uniform (n : Nat) : Measure (Bits n) :=
  Measure.uniformOfFinset Finset.univ

theorem card (n : Nat) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

theorem uniform_singleton (x : Bits n) : uniform n {x} = 1 / 2 ^ n := by
  simp [uniform, one_div]

instance (n : Nat) : IsProbabilityMeasure (uniform n) where
  measure_univ := by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp only [uniform_singleton, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, one_div]
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)

theorem uniform_real_singleton (x : Bits n) : (uniform n).real {x} = 1 / 2 ^ n := by
  simp [measureReal_def, uniform_singleton]

theorem joint [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) (I : Finset Nat)
    (x : Nat → Bits n) :
    law μ (uniform n) {ω | ω.1 ∈ E ∧ ∀ i ∈ I, ω.2 i = x i} =
      μ E * (1 / 2 ^ n) ^ I.card := by
  have eq := law_cylinder μ (uniform n) E I (fun i ↦ {x i})
    (fun _ _ ↦ measurableSet_singleton _)
  rw [show {ω : Coins Ω (Bits n) | ω.1 ∈ E ∧ ∀ i ∈ I, ω.2 i = x i} =
    E ×ˢ Set.pi (↑I : Set Nat) (fun i ↦ {x i}) from rfl, eq]
  simp only [uniform_singleton, Finset.prod_const]

theorem joint_real [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) (I : Finset Nat)
    (x : Nat → Bits n) :
    (law μ (uniform n)).real {ω | ω.1 ∈ E ∧ ∀ i ∈ I, ω.2 i = x i} =
      μ.real E * (1 / 2 ^ n) ^ I.card := by
  simp [measureReal_def, joint]

def Before (j : Nat) (u v : Coins Ω K) : Prop :=
  u.1 = v.1 ∧ ∀ i < j, u.2 i = v.2 i

def Past (j : Nat) (E : Set (Coins Ω K)) : Prop :=
  ∀ u v, Before j u v → (u ∈ E ↔ v ∈ E)

section Independence

variable [MeasurableSpace Ω] [MeasurableSpace K]

def initial (j : Nat) (ω : Coins Ω K) : Fin j → K := fun i ↦ ω.2 i

theorem measurable_initial (j : Nat) : Measurable (initial (Ω := Ω) (K := K) j) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp measurable_snd

theorem partition [MeasurableSingletonClass K] [Fintype K] (ρ : Measure (Coins Ω K))
    {E : Set (Coins Ω K)} (hE : MeasurableSet E) (j : Nat) :
    ρ E = ∑ p : Fin j → K, ρ (initial j ⁻¹' {p} ∩ E) := by
  have eq := sum_measure_preimage_singleton (μ := ρ.restrict E)
    (f := initial (Ω := Ω) (K := K) j) Finset.univ (fun p _ ↦
      (measurableSet_singleton p).preimage (measurable_initial _))
  simpa only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply' hE,
    Set.univ_inter] using eq.symm

variable [MeasurableSingletonClass K] (μ : Measure Ω) (ν : Measure K)
  [IsProbabilityMeasure ν]

theorem cell_independent {E : Set (Coins Ω K)} (past : Past j E) {A : Set K}
    (hA : MeasurableSet A) (p : Fin j → K) :
    law μ ν (initial j ⁻¹' {p} ∩ (E ∩ {ω | ω.2 j ∈ A})) =
      law μ ν (initial j ⁻¹' {p} ∩ E) * ν A := by
  obtain ⟨k₀⟩ := nonempty_of_isProbabilityMeasure ν
  let z (i : Nat) := if h : i < j then p ⟨i, h⟩ else k₀
  let s : Set Ω := {x | (x, z) ∈ E}
  let B (i : Nat) : Set K := if i = j then A else {z i}
  have hB (i : Nat) : MeasurableSet (B i) := by
    unfold B
    split
    · exact hA
    · exact measurableSet_singleton _
  have Bj : B j = A := by simp [B]
  let I := Finset.range j
  have cell : initial j ⁻¹' {p} ∩ E = s ×ˢ Set.pi (↑I : Set Nat) B := by
    ext x
    have match_z : initial j x = p ↔ ∀ i < j, x.2 i = z i := by
      constructor
      · intro he i hi
        simpa [initial, z, hi] using congrFun he ⟨i, hi⟩
      · intro he
        funext i
        simpa [initial, z, i.isLt] using he i.val i.isLt
    have cylinder : x.2 ∈ Set.pi (↑I : Set Nat) B ↔ ∀ i < j, x.2 i = z i := by
      constructor
      · intro h i hi
        simpa [B, hi.ne] using h i (Finset.mem_range.mpr hi)
      · intro h i hi
        have lt := Finset.mem_range.mp hi
        simpa [B, lt.ne] using h i lt
    change initial j x = p ∧ x ∈ E ↔ x.1 ∈ s ∧ x.2 ∈ Set.pi (↑I : Set Nat) B
    rw [match_z, cylinder]
    exact ⟨fun h ↦ ⟨(past x (x.1, z) ⟨rfl, h.1⟩).mp h.2, h.1⟩,
      fun h ↦ ⟨h.2, (past x (x.1, z) ⟨rfl, h.2⟩).mpr h.1⟩⟩
  have add : (s ×ˢ Set.pi (↑I : Set Nat) B) ∩ {ω : Coins Ω K | ω.2 j ∈ A} =
      s ×ˢ Set.pi (↑(insert j I) : Set Nat) B := by
    rw [Finset.coe_insert, Set.insert_pi, Bj]
    ext x
    exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [← Set.inter_assoc, cell, add, law_cylinder _ _ _ _ _ (fun i _ ↦ hB i),
    law_cylinder _ _ _ _ _ (fun i _ ↦ hB i), Finset.prod_insert (by simp [I]), Bj,
    mul_comm (ν A), mul_assoc]

theorem independent [Fintype K] {E : Set (Coins Ω K)} (hE : MeasurableSet E)
    (past : Past j E) {A : Set K} (hA : MeasurableSet A) :
    law μ ν (E ∩ {ω | ω.2 j ∈ A}) = law μ ν E * ν A := by
  have hm : MeasurableSet {ω : Coins Ω K | ω.2 j ∈ A} :=
    hA.preimage ((measurable_pi_apply j).comp measurable_snd)
  rw [partition _ (hE.inter hm) j, partition _ hE j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ cell_independent μ ν past hA p

end Independence

theorem past_singleton [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Set (Coins Ω (Bits n))} (hE : MeasurableSet E) (past : Past j E) (x : Bits n) :
    law μ (uniform n) (E ∩ {ω | ω.2 j = x}) = law μ (uniform n) E * (1 / 2 ^ n) := by
  rw [← uniform_singleton x]
  exact independent μ (uniform n) hE past (measurableSet_singleton x)

section Requests

variable {U S R : Type} (D : Source U Ω S R K) {x y : Coins Ω K}

theorem challenge_at (κ : Nat) (s : S) (u : U) (ctr : Nat) (ω : Coins Ω K) :
    let a := D.game.call κ ω (s, j) (.challenge u ctr) (some false)
    a.state.2 = j + 1 ∧
      a.reply = D.encode ((D.challenge κ ω.1 s u ctr).reply.map fun _ ↦ ω.2 j) :=
  ⟨rfl, rfl⟩

def target (j : Nat) (t : Transcript U) : Option (Query U) :=
  (t.log.filter Query.isChallenge)[j]?

theorem target_later (t : Transcript U) (r : Request U) (a : Answer S R)
    {k : Nat} (later : k + r.cost ≤ j) :
    target (j - k) (t.record r a) = target (j - (k + r.cost)) t := by
  have flag : (r.record a).isChallenge = decide (r.cost ≠ 0) := by cases r <;> rfl
  unfold target
  rw [Transcript.record]
  dsimp only
  rw [List.filter_cons, flag]
  by_cases ordinary : r.cost = 0
  · simp [ordinary]
  have one : r.cost = 1 := by cases r <;> simp_all [Request.cost]
  have index : j - k = j - (k + r.cost) + 1 := by omega
  simp [ordinary, index]

theorem target_now (t : Transcript U) (r : Request U) (a : Answer S R)
    (challenge : r.cost ≠ 0) : target 0 (t.record r a) = some (r.record a) := by
  have flag : (r.record a).isChallenge = true := by cases r <;> simp_all [Request.cost, Request.record,
    Query.isChallenge]
  simp [target, Transcript.record, flag]

theorem call_before (κ : Nat) (st : S × Nat) (r : Request U) (b : Option Bool)
    (h : Before j x y) (later : st.2 + r.cost ≤ j) :
    D.game.call κ x st r b = D.game.call κ y st r b := by
  by_cases ordinary : r.cost = 0
  · cases r <;> simp_all [Request.cost, Source.game, Source.offer, Source.prepare, h.1]
  · simp only [Source.game, Source.offer, h.1, h.2 st.2 (by omega)]

theorem log_entry (κ : Nat) (st : S × Nat) (r : Request U) (b : Option Bool)
    (base : x.1 = y.1) :
    r.record (D.game.call κ x st r b) = r.record (D.game.call κ y st r b) := by
  cases r <;> rcases b with _ | (_ | _) <;>
    simp only [Request.record, Source.game, Source.offer, Source.prepare, Offer.pick, Offer.fake, base]

theorem execute_target (κ : Nat) (w : Nat → Bool) (st : S × Nat)
    (a : Strategy U R) (h : Before j x y) (hk : st.2 ≤ j) :
    target (j - st.2) (D.game.execute κ x w st.2 st a) =
      target (j - st.2) (D.game.execute κ y w st.2 st a) := by
  induction a generalizing st with
  | stop => rfl
  | ask r next ih =>
    dsimp only [Game.execute]
    let bit := if r.cost = 0 then none else some (w st.2)
    by_cases later : st.2 + r.cost ≤ j
    · have adv := D.advance κ y st r bit
      rw [target_later _ _ _ later, target_later _ _ _ later, call_before D _ _ _ _ h later, ← adv]
      exact ih _ _ (adv.trans_le later)
    · have one : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
      have hc : r.cost ≠ 0 := by omega
      rw [show j - st.2 = 0 by omega, target_now _ _ _ hc, target_now _ _ _ hc,
        log_entry D _ _ _ _ h.1]

theorem run_target (A : Game.Player U R) (κ : Nat) (w : Nat → Bool) (h : Before j x y) :
    target j (D.game.run A κ w x) = target j (D.game.run A κ w y) := by
  let start := D.init κ y.1
  have eq := execute_target D κ w (start.1, 0) (A start.2) h (Nat.zero_le _)
  simpa only [Game.run, Source.game, h.1, Nat.sub_zero, start] using eq

theorem target_past (A : Game.Player U R) (κ j : Nat) (w : Nat → Bool)
    (test : Option (Query U) → Prop) :
    Past j {ω | test (target j (D.game.run A κ w ω))} := by
  intro u v h
  simp only [Set.mem_ofPred_eq, run_target D A κ w h]

end Requests

theorem target_joint {U S R : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Source U Ω S R (Bits n)) (A : Game.Player U R) (κ j : Nat) (w : Nat → Bool)
    (test : Option (Query U) → Prop)
    (meas : MeasurableSet {ω | test (target j (D.game.run A κ w ω))}) (z : Bits n) :
    let E := {ω | test (target j (D.game.run A κ w ω))}
    law μ (uniform n) (E ∩ {ω | ω.2 j = z}) = law μ (uniform n) E * (1 / 2 ^ n) :=
  past_singleton μ meas (target_past D A κ j w test) z

end Proofs.BeeKEM.Security.IdealSecret
