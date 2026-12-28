module

public import Proofs.BeeKEM.PPT.Samplers

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret Oracle
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Fair)

private theorem prod_toPMF {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [Countable Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).toPMF = μ.toPMF.bind fun x ↦ ν.toPMF.map (Prod.mk x) := by
  classical
  apply PMF.ext
  rintro ⟨x,y⟩
  rw [Measure.toPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod, PMF.bind_apply,
    tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y, ite_eq_left rfl]
    · rfl
    intro c hc
    exact ite_eq_right fun h ↦ hc (Prod.mk.inj h).2.symm
  intro z hz
  simp [PMF.map_apply, Ne.symm hz]

private theorem fair_toPMF {X : Type} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (F : Fair X) :
    (Setup.distribution F).toPMF =
      (IdealSecret.uniform F.length).toPMF.map fun t ↦ (F.run t).value := by
  rw [PMF.toPMF_eq_iff_toMeasure_eq, ← PMF.toMeasure_map _ _ (measurable_of_finite _),
    Measure.toPMF_toMeasure]
  rfl

variable {P : Nat → Suite} {bits : Nat → Nat} {S : Setup P bits} {W : Wire P} {C : Local}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

section Pairs

variable [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK]

theorem sample_key [∀ z, MeasurableSingletonClass (P z).DK]
    (join : Word × Word → Word) (pairs : PairCorrect S W C) (share : ShareCorrect S W C)
    (b : Bool) (z : Nat) :
    sampleKey S C join b z = keyLaw S (Wire.keyInput S W join) b z := by
  let : Countable (P z).SK := (S.e z).injective.countable
  let : Countable (P z).DK := (S.key z).injective.countable
  simp only [sampleKey, toss, keyLaw, Setup.S, prod_toPMF, fair_toPMF, PMF.map_bind,
    PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Setup.keys]
  cases b <;> simp [pairs z, share z, Wire.keyInput, OneKey.Meter.challenge, Setup.enc]

theorem sample_root (join : Word × Word → Word) (pairs : PairCorrect S W C)
    (b : Bool) (z : Nat) :
    sampleRoot S C join b z = rootLaw S (W.rootInput bits join) b z := by
  let : Countable (P z).SK := (S.e z).injective.countable
  simp only [sampleRoot, toss, rootLaw, Setup.S, prod_toPMF, fair_toPMF, PMF.map_bind,
    PMF.bind_map, PMF.map_comp, Function.comp_def]
  cases b <;> simp [pairs z, Wire.rootInput, message]

end Pairs

theorem sample_cipher [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins] (enc : EncryptCorrect S W C)
    (z : Nat) (x : Word) (hx : valid S z x = true) :
    sampleCipher S C z x = encrypt S W.ciphertext z x := by
  let : Countable (P z).DK := (S.key z).injective.countable
  have msg : message S z (unpack S z x) = x := by simpa [valid] using hx
  simp only [sampleCipher, toss, encrypt, Setup.S, prod_toPMF, fair_toPMF, PMF.map_bind,
    PMF.bind_map, PMF.map_comp, Function.comp_def, Setup.keys, Wire.ciphertext]
  apply congrArg (PMF.bind _)
  funext k
  congr 1
  funext t
  simpa only [msg] using enc z (unpack S z x) k t

end Proofs.BeeKEM.Security.PPT
