module

public import Proofs.BeeKEM.Security.PlainRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret Batch.Path

variable {P : Suite} {n m q h : Nat}

abbrev FlexTrial (P : Suite) (n m q h : Nat) :=
  Flex.Sample P (Plain.Reserve P n m q h) n h (count m q h)

def stripFlex (w : FlexTrial P n m q h) : Sample P n m q h :=
  (((w.1.1.1.1, w.1.1.1.2.1), w.1.1.2), w.1.2)

def encodeTrial (enc : P.DK → Bits n) (w : FlexTrial P n m q h) : Plain.Trial P n m q h :=
  (w.1, enc ∘ w.2)

def refreshRaw (τ : Sample P n m q h → Side P n m q h) (j : Slot q)
    (w : Plain.Trial P n m q h) : Plain.Reserve P n m q h :=
  (τ (Plain.strip w), Function.update w.1.1.1.2.2 j w.2)

def refreshFlex (enc : P.DK → Bits n) (τ : Sample P n m q h → Side P n m q h)
    (j : Slot q) (w : FlexTrial P n m q h) : Plain.Reserve P n m q h :=
  (τ (stripFlex w), Function.update w.1.1.1.2.2 j (enc ∘ w.2))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem sideFlex_preserving (n m q h : Nat) :
    MeasurePreserving (fun w : FlexTrial P n m q h ↦ w.1.1.1.2)
      (Flex.samples (Plain.supply S n m q h) n h (count m q h)) (Plain.reserve S n m q h) := by
  let R := Plain.supply S n m q h
  let r := (S.root.prod (uniform n)).prod (Plain.reserve S n m q h)
  have d : MeasurePreserving Prod.fst (Flex.samples R n h (count m q h))
      (Batch.Pool.samples R n h (count m q h)) := measurePreserving_fst
  have c : MeasurePreserving Prod.fst (Batch.Pool.samples R n h (count m q h))
      (Batch.Pool.own R n h (count m q h)) := measurePreserving_fst
  have b : MeasurePreserving Prod.fst (Batch.Pool.own R n h (count m q h)) r :=
    measurePreserving_fst
  have a : MeasurePreserving Prod.snd r (Plain.reserve S n m q h) := measurePreserving_snd
  exact a.comp (b.comp (c.comp d))

theorem peelFlex (n m q h : Nat) :
    MeasurePreserving (fun w : FlexTrial P n m q h ↦ ((stripFlex w, w.1.1.1.2.2), w.2))
      (Flex.samples (Plain.supply S n m q h) n h (count m q h))
      (((samples S n m q h).prod (Plain.grid n q h)).prod (Measure.pi fun _ : Fin h ↦ S.keys)) := by
  let r := source S n m q h
  exact (Varying.pull (S.root.prod (uniform n)) (sideLaw S n m q h) (Plain.grid n q h)
    (Measure.pi fun _ : Fin h ↦ Batch.Pool.localLaw r (count m q h))
    (Batch.Pool.pool r (count m q h))).prod (MeasurePreserving.id _)

theorem stripFlex_preserving (n m q h : Nat) :
    MeasurePreserving stripFlex (Flex.samples (Plain.supply S n m q h) n h (count m q h))
      (samples S n m q h) :=
  measurePreserving_fst.comp (measurePreserving_fst.comp (peelFlex S n m q h))

theorem stripRaw_preserving (n m q h : Nat) :
    MeasurePreserving Plain.strip (Raw.samples (Plain.supply S n m q h) n h (count m q h))
      (samples S n m q h) :=
  measurePreserving_fst.comp (measurePreserving_fst.comp (Plain.peel S n m q h))

variable {τ : Sample P n m q h → Side P n m q h} {enc : P.DK → Bits n}

theorem encodeTrial_preserving (m q h : Nat)
    (uniformKey : MeasurePreserving enc S.keys (uniform n)) :
    MeasurePreserving (encodeTrial enc)
      (Flex.samples (Plain.supply S n m q h) n h (count m q h))
      (Raw.samples (Plain.supply S n m q h) n h (count m q h)) :=
  (MeasurePreserving.id (Batch.Pool.samples (Plain.supply S n m q h) n h (count m q h))).prod
    (measurePreserving_pi (fun _ : Fin h ↦ S.keys) (fun _ ↦ uniform n)
      (f := fun _ ↦ enc) (fun _ ↦ uniformKey))

theorem refreshRaw_preserving (j : Slot q)
    (hτ : MeasurePreserving τ (samples S n m q h) (sideLaw S n m q h)) :
    MeasurePreserving (refreshRaw τ j)
      (Raw.samples (Plain.supply S n m q h) n h (count m q h)) (Plain.reserve S n m q h) := by
  have change := FiniteRefresh.refresh_preserving
    (fun _ : Slot q ↦ Measure.pi fun _ : Fin h ↦ uniform n) (samples S n m q h) j
  exact (hτ.prod (MeasurePreserving.id (Plain.grid n q h))).comp
    (change.comp (Plain.peel S n m q h))

theorem refreshFlex_preserving (j : Slot q)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (hτ : MeasurePreserving τ (samples S n m q h) (sideLaw S n m q h)) :
    MeasurePreserving (refreshFlex enc τ j)
      (Flex.samples (Plain.supply S n m q h) n h (count m q h)) (Plain.reserve S n m q h) :=
  (refreshRaw_preserving S j hτ).comp (encodeTrial_preserving S m q h uniformKey)

end Proofs.BeeKEM.Security.Live.Wide.Select
