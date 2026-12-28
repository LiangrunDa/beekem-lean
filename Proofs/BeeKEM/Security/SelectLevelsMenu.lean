module

public import Proofs.BeeKEM.Security.SelectLevelsFairLaw
public import Proofs.BeeKEM.Security.OraclePaperWireBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

variable {a : Programs (fun z ↦ Atomic.Key (P z))}
    {b : Programs (fun z ↦ Atomic.Cipher (P z))}
    {o : Programs (fun z ↦ Atomic.Output (P z) (bits z))} {fee : Nat → Nat}

def menu (q fee : Nat → Nat) (a : Programs (fun z ↦ Atomic.Key (P z)))
    (b : Programs (fun z ↦ Atomic.Cipher (P z))) : Paper.Menu P :=
  ⟨fun u ↦ u = bounded q fee a,fun u ↦ u = bounded q fee b⟩

variable (G : Plans m q L) (C : Classifiers G) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (d : Target.Selectors m q) (T : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0))
    (A : Phase.Private.Original P bits m σ (fun _ ↦ 0))

def flexMenu : Paper.Menu P :=
  menu q (preload L h d S T) (flexShare G C hh S d T) (flexEnc G C hh S d T)

def rawMenu : Paper.Menu P :=
  menu q (preload L h d S A) (rawShare G C hh S d A) (rawEnc G C hh S d A)

def rawRoot : RandomBits.OutputClass P bits :=
  fun v ↦ v = bounded q (preload L h d S A) (rawExpose G C hh S d A)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def Checks (S : Setup P bits) (q : Nat → Nat) (J : Paper.Menu P) : Prop :=
  RandomBits.Unary.HKR S.S S.T q J.share ∧
  RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits) J.encrypt

variable {S} {ι : Type*} {F : ι → Paper.Menu P} {reveal : Bool}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Checks.of_core (sec : Paper.Menu.Core S q reveal F) (i : ι) :
    Checks S q (F i) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact ⟨Paper.HKR.unary (Paper.HKR.keys_iff.mp sec.hk i) Paper.image_hk,
    Paper.CPA.unary (Paper.CPA.ciphers_iff.mp sec.se i) Paper.image_cpa⟩

theorem Checks.of_wire {B : Paper.Wire S} (sec : B.Secure q reveal F) (ok : S.Fast)
    (cheap : B.Fast) (i : ι) : Checks S q (F i) :=
  sec.item ok cheap i

variable (pq : PolyBound q) (ok : S.Fast) (cheap : PolyBound fee)

include pq ok cheap

theorem Checks.small (sec : Checks S q (menu q fee a b))
    (ak : RandomBits.Fast (fun _ ↦ Atomic.keyCost) a)
    (bk : RandomBits.Fast (fun z ↦ Atomic.cipherCost (Atomic.length P bits z)) b)
    {x y : Amount} (hx : ∀ z k, x z k ≤
      2 * RandomBits.keyGap (S.S z).pairs (S.S z).keys (a z k))
    (hy : ∀ z k, y z k ≤ 2 * RandomBits.cipherGap (S.S z).keys (S.S z).coins (b z k)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (cut q x z k)) ∧
    UniformSmall (fun z k ↦ ENNReal.ofReal (cut q y z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have hk := RandomBits.Unary.HKR.full pq (S.fast ok) S.law
    (bounded_stable q fee a (fun z ↦ RandomBits.keyGap (S.S z).pairs (S.S z).keys)) sec.1
  have se := RandomBits.Unary.CPA.full pq (S.fast ok) S.law
    (bounded_stable q fee b (fun z ↦ RandomBits.cipherGap (S.S z).keys (S.S z).coins)) sec.2
  exact ⟨RandomBits.Secure.bound hk rfl (bounded_fast q cheap ak)
    (fun z k _ ↦ hx z (clipped q z k)),
    RandomBits.Secure.bound se rfl (bounded_fast q cheap bk)
      (fun z k _ ↦ hy z (clipped q z k))⟩

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] in
theorem output_small
    (sec : RandomBits.Unary.Root S.S S.T q S.e (fun v ↦ v = bounded q fee o))
    (fast : RandomBits.Fast (fun _ ↦ Atomic.outputCost) o)
    {x : Amount} (hx : ∀ z k, x z k ≤ 2 * RandomBits.outputGap (S.S z).pairs (S.e z) (o z k)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (cut q x z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have out := RandomBits.Unary.Root.full pq (S.fast ok) S.law ok.bits
    (bounded_stable q fee o (fun z ↦ RandomBits.outputGap (S.S z).pairs (S.e z))) sec
  exact RandomBits.Secure.bound out rfl (bounded_fast q cheap fast)
    (fun z k _ ↦ hx z (clipped q z k))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
