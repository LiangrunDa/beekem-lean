module

public import Proofs.BeeKEM.PPT.PMFLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret Oracle
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

abbrev Word := List Bool
abbrev Test := Nat → Word → PMF Bool
abbrev Reader := (Nat × Word) × Word → Bool
abbrev Prepare := Nat × Word → (Word × Word) × Word
abbrev Finish := Nat × Word × Word → Bool

noncomputable def toss (n : Nat) : PMF Word :=
  (IdealSecret.uniform n).toPMF.map List.ofFn

noncomputable def readTest (n : Nat → Nat) (f : Reader) : Test :=
  fun z x ↦ (toss (n z)).map fun t ↦ f ((z,x),t)

noncomputable def lrGame (valid : Nat → Word → Bool) (encrypt : Nat → Word → PMF Word)
    (choose : Nat → PMF ((Word × Word) × Word)) (guess : Nat → Word → Word → PMF Bool)
    (b : Bool) (z : Nat) : PMF Bool :=
  (choose z).bind fun p ↦
    if valid z p.1.1 && valid z p.1.2 then
      (encrypt z (if b then p.1.2 else p.1.1)).bind (guess z p.2)
    else PMF.pure false

noncomputable def pick (n : Nat → Nat) (f : Prepare) (z : Nat) : PMF ((Word × Word) × Word) :=
  (toss (n z)).map fun t ↦ f (z,t)

noncomputable def answer (g : Finish) (z : Nat) (s c : Word) : PMF Bool := PMF.pure (g (z,s,c))

def GameSmall (g : Bool → Nat → PMF Bool) : Prop :=
  Negligible (fun z ↦ ENNReal.ofReal |(g true z true).toReal - (g false z true).toReal|)

variable {P : Nat → Suite} {bits : Nat → Nat} (S : Setup P bits)

def message (z : Nat) (x : (P z).SK) : Word := List.ofFn (S.e z x)

def unpack (z : Nat) (w : Word) : (P z).SK :=
  S.decode z fun i ↦ w[i.val]?.getD false

def valid (z : Nat) (w : Word) : Bool := message S z (unpack S z w) == w

theorem unpack_message (z : Nat) (x : (P z).SK) : unpack S z (message S z x) = x := by
  refine Eq.trans (congrArg (S.decode z) ?_) (S.parse z x)
  funext i
  simp [message, i.isLt]

theorem valid_message (z : Nat) (x : (P z).SK) : valid S z (message S z x) = true := by
  simp [valid, unpack_message]

abbrev KeyEncoding (P : Nat → Suite) := ∀ z, OneKey.Meter.Input (P z) → Word
abbrev RootEncoding (P : Nat → Suite) (bits : Nat → Nat) :=
  ∀ z, (P z).PK → Bits (bits z) → Word
abbrev CTEncoding (P : Nat → Suite) := ∀ z, (P z).CT → Word

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

noncomputable def keyLaw (E : KeyEncoding P) (b : Bool) (z : Nat) : PMF Word :=
  letI : Countable (P z).SK := (S.e z).injective.countable
  letI : Countable (P z).DK := (S.key z).injective.countable
  (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys).toPMF.map fun y ↦
    E z (OneKey.Meter.challenge b y)

noncomputable def rootLaw (E : RootEncoding P bits) (b : Bool) (z : Nat) : PMF Word :=
  letI : Countable (P z).SK := (S.e z).injective.countable
  ((S.S z).pairs.prod (IdealSecret.uniform (bits z))).toPMF.map fun y ↦
    E z y.1.1 (if b then S.e z y.1.2 else y.2)

noncomputable def encrypt (E : CTEncoding P) (z : Nat) (w : Word) : PMF Word :=
  letI : Countable (P z).DK := (S.key z).injective.countable
  ((S.S z).keys.prod (S.S z).coins).toPMF.map fun y ↦
    E z ((P z).enc y.1 (unpack S z w) y.2)

end Proofs.BeeKEM.Security.PPT
