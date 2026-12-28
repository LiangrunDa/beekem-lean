module

public import Proofs.BeeKEM.Security.PhaseCostLearningDraw
public import Proofs.BeeKEM.Security.LotteryCostRetryGenerator

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice)
open Lottery.AddressSampler (finite)
open scoped ENNReal

open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Lottery.AddressSampler (finite_prod finite_preserving)

open Lottery.Retry.Compile.Entry (unpack unpack_value)

structure Fair (α : Type) where
  length : Nat
  run : Bits length → Tick α

namespace Fair

variable {α : Type} (A : Fair α)

def generator : Generator α where
  width := 2^A.length
  pos := by positivity
  read s :=
    let a := unpack s
    let v := A.run a.value
    ⟨v.value,a.steps+v.steps+3⟩

theorem value (s : Fin (2^A.length)) :
    A.generator.get s = (A.run (Lottery.Retry.bits A.length s)).value := by
  simp only [generator,Generator.get,unpack_value]

theorem steps {p : Nat} (small : ∀ x, (A.run x).steps ≤ p) (s : Fin A.generator.width) :
    (A.generator.read s).steps ≤ fillBound A.length 8 + p + 3 := by
  apply Nat.add_le_add_right _ 3
  exact Nat.add_le_add (table_steps fun _ ↦ le_rfl) (small _)

def Law [MeasurableSpace α] (μ : Measure α) : Prop :=
  MeasurePreserving (fun x ↦ (A.run x).value) (uniform A.length) μ

theorem law [MeasurableSpace α] {μ : Measure α} (ok : A.Law μ) :
    A.generator.Law μ := by
  have eq : A.generator.get = (fun x ↦ (A.run x).value) ∘ Lottery.Retry.bits A.length :=
    funext A.value
  unfold Generator.Law
  rw [eq]
  exact ok.comp (finite_preserving _)

variable {α : Nat → Type} {A : ∀ z, Fair (α z)}

structure Fast (A : ∀ z, Fair (α z)) : Prop where
  length : PolyBound (fun z ↦ (A z).length)
  cost : ∃ p, PolyBound p ∧ ∀ z x, ((A z).run x).steps ≤ p z

theorem fast (ok : Fast A) : Generator.Fast (fun z ↦ (A z).generator) := by
  obtain ⟨p,pp,u⟩ := ok.cost
  exact ⟨Lottery.short_pow ok.length,_,
    ((fill_poly ok.length (PolyBound.const 8)).add pp).add (PolyBound.const 3),
    fun z ↦ (A z).steps (u z)⟩

def identity (n : Nat) : Fair (Bits n) := ⟨n,fun x ↦ ⟨x,1⟩⟩

theorem identity_law (n : Nat) : (identity n).Law (uniform n) :=
  MeasurePreserving.id _

theorem identity_fast {n : Nat → Nat} (pn : PolyBound n) :
    Fast (fun z ↦ identity (n z)) :=
  ⟨pn,_,PolyBound.const 1,fun _ _ ↦ le_rfl⟩

end Fair

structure FairSources (P : Nat → Suite) where
  pairs : ∀ z, Fair (Batch.Pair (P z))
  keys : ∀ z, Fair (P z).DK
  coins : ∀ z, Fair (P z).Coins

namespace FairSources

variable {P : Nat → Suite} (T : FairSources P)

def primitive : Primitive P where
  pairs z := (T.pairs z).generator
  keys z := (T.keys z).generator
  coins z := (T.coins z).generator

theorem fast (a : Fair.Fast T.pairs) (b : Fair.Fast T.keys) (c : Fair.Fast T.coins) :
    T.primitive.Fast := ⟨Fair.fast a,Fair.fast b,Fair.fast c⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem law (a : ∀ z, (T.pairs z).Law (S z).pairs) (b : ∀ z, (T.keys z).Law (S z).keys)
    (c : ∀ z, (T.coins z).Law (S z).coins) : T.primitive.Law S :=
  ⟨fun z ↦ Fair.law _ (a z),fun z ↦ Fair.law _ (b z),fun z ↦ Fair.law _ (c z)⟩

end FairSources

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
