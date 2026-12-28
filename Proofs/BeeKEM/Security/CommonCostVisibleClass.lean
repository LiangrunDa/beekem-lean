module

public import Proofs.BeeKEM.Security.CommonCostVisibleEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Meter.Class

open IdealSecret Batch.Path
open Compile (OriginalTests DerivedTests)
open Route.Meter (Designs Implement)
open Lottery (RawPolicy FlexPolicy)

structure RawSource (P : Nat → Suite) (bits m q h L : Nat → Nat) where
  branch : Nat → Type
  state : Nat → Type
  hits : Nat → Nat
  plan : Designs branch m q L hits
  read : Originals P branch m q h L
  menu : Implement plan
  route : Choose read
  policy : RawPolicy P bits m state

structure FlexSource (P : Nat → Suite) (bits m q h L : Nat → Nat) where
  branch : Nat → Type
  state : Nat → Type
  hits : Nat → Nat
  plan : Designs branch m q L hits
  read : Variants P branch m q h L
  menu : Implement plan
  route : ChooseTag read
  policy : FlexPolicy P bits m q state

variable {P : Nat → Suite} {X σ : Nat → Type} {bits m q h L M : Nat → Nat}
    {J : Designs X m q L M} {pick : Originals P X m q h L} {tag : Variants P X m q h L}
    {V : Implement J} {U : Choose pick} {T : ChooseTag tag}

def rawSource (V : Implement J) (U : Choose pick) (Y : RawPolicy P bits m σ) :
    RawSource P bits m q h L := ⟨X,σ,M,J,pick,V,U,Y⟩

def flexSource (V : Implement J) (T : ChooseTag tag) (Y : FlexPolicy P bits m q σ) :
    FlexSource P bits m q h L := ⟨X,σ,M,J,tag,V,T,Y⟩

def RawSource.Accepts (W : RawSource P bits m q h L → Prop)
    (K : RawSource P bits m q h L → Prop) :=
  ∃ D, W D ∧ RawBudget D.menu D.route ∧ K D

def FlexSource.Accepts (W : FlexSource P bits m q h L → Prop)
    (K : FlexSource P bits m q h L → Prop) :=
  ∃ D, W D ∧ FlexBudget D.menu D.route ∧ K D

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}

structure RawAll (W : RawSource P bits m q h L → Prop)
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Raw.batch (Wide.Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ (RawSource.Accepts W fun D ↦
      OriginalTests.Key (RawCert D.menu D.route D.policy) D.policy.unit a) ∧
        Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Raw.batch (Wide.Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ (RawSource.Accepts W fun D ↦
      OriginalTests.Cipher (RawCert D.menu D.route D.policy) D.policy.unit a) ∧
        Oracle.Single.Allowed len a)
  output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
    (fun z ↦ Raw.publicSide (Wide.Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
      (L z * budget q z))
    (fun a ↦ RawSource.Accepts W fun D ↦
      OriginalTests.Output (RawCert D.menu D.route D.policy) D.policy.unit a)

structure FlexAll (W : FlexSource P bits m q h L → Prop)
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  uniformKey : ∀ z, MeasureTheory.MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Flex.batch (Wide.Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ (FlexSource.Accepts W fun D ↦
      DerivedTests.Key (FlexCert D.menu D.route D.policy) D.policy.unit a) ∧
        Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Flex.batch (Wide.Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ (FlexSource.Accepts W fun D ↦
      DerivedTests.Cipher (FlexCert D.menu D.route D.policy) D.policy.unit a) ∧
        Oracle.Single.Allowed len a)

theorem raw_tests {W : RawSource P bits m q h L → Prop} {Y : RawPolicy P bits m σ}
    (G : RawAll W S len e) (admit : W (rawSource V U Y)) (ready : RawBudget V U) :
    RawGames V U Y S len e where
  independent := G.independent
  lengths := G.lengths
  nike a ok := G.nike a ⟨⟨rawSource V U Y,admit,ready,ok.1⟩,ok.2⟩
  se a ok := G.se a ⟨⟨rawSource V U Y,admit,ready,ok.1⟩,ok.2⟩
  output a ok := G.output a ⟨rawSource V U Y,admit,ready,ok⟩

theorem flex_tests {W : FlexSource P bits m q h L → Prop} {Y : FlexPolicy P bits m q σ}
    (G : FlexAll W S len enc) (admit : W (flexSource V T Y)) (ready : FlexBudget V T) :
    FlexGames V T Y S len enc where
  independent := G.independent
  uniformKey := G.uniformKey
  lengths := G.lengths
  nike a ok := G.nike a ⟨⟨flexSource V T Y,admit,ready,ok.1⟩,ok.2⟩
  se a ok := G.se a ⟨⟨flexSource V T Y,admit,ready,ok.1⟩,ok.2⟩

theorem RawAll.of_tests {W : RawSource P bits m q h L → Prop}
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (tests : ∀ D, W D → RawBudget D.menu D.route → RawGames D.menu D.route D.policy S len e) :
    RawAll W S len e where
  independent := independent
  lengths := lengths
  nike a ok := by
    obtain ⟨⟨D,admit,ready,run⟩,legal⟩ := ok
    exact (tests D admit ready).nike a ⟨run,legal⟩
  se a ok := by
    obtain ⟨⟨D,admit,ready,run⟩,legal⟩ := ok
    exact (tests D admit ready).se a ⟨run,legal⟩
  output a ok := by
    obtain ⟨D,admit,ready,run⟩ := ok
    exact (tests D admit ready).output a run

theorem FlexAll.of_tests {W : FlexSource P bits m q h L → Prop}
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (uniformKey : ∀ z, MeasureTheory.MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (lengths : ∀ z x y, len z x = len z y)
    (tests : ∀ D, W D → FlexBudget D.menu D.route → FlexGames D.menu D.route D.policy S len enc) :
    FlexAll W S len enc where
  independent := independent
  uniformKey := uniformKey
  lengths := lengths
  nike a ok := by
    obtain ⟨⟨D,admit,ready,run⟩,legal⟩ := ok
    exact (tests D admit ready).nike a ⟨run,legal⟩
  se a ok := by
    obtain ⟨⟨D,admit,ready,run⟩,legal⟩ := ok
    exact (tests D admit ready).se a ⟨run,legal⟩

theorem RawAll.restrict {W W' : RawSource P bits m q h L → Prop}
    (G : RawAll W S len e) (sub : ∀ D, W' D → W D) : RawAll W' S len e :=
  .of_tests G.independent G.lengths fun D admit ready ↦
    raw_tests (V := D.menu) (U := D.route) G (sub D admit) ready

theorem FlexAll.restrict {W W' : FlexSource P bits m q h L → Prop}
    (G : FlexAll W S len enc) (sub : ∀ D, W' D → W D) : FlexAll W' S len enc :=
  .of_tests G.independent G.uniformKey G.lengths fun D admit ready ↦
    flex_tests (V := D.menu) (T := D.route) G (sub D admit) ready

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Meter.Class
