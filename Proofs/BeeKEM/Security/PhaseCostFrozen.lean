module

public import Proofs.BeeKEM.Security.PhaseCostAutoMain
public import Proofs.BeeKEM.Security.PhaseStatic
public import Proofs.BeeKEM.Security.CommonCostCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter (Kit)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Meter (Schedule work work_poly rawCollect flexCollect rawCollect_steps flexCollect_steps)
open Lottery (Short)
open Cost (Tick)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter (Watch)
open Compile (Catalog Builders BuildTime Source)

def asleep (P : Suite) (n m : Nat) : Watch P n m Unit where
  start _ := ⟨(),1⟩
  stop _ _ := ⟨true,1⟩
  step _ _ _ := ⟨(),1⟩

theorem asleep_within (P : Suite) (n m q b : Nat) :
    (asleep P n m).Within q (b+1) :=
  ⟨fun _ ↦ Nat.succ_pos b,fun _ _ _ _ _ ↦ Nat.succ_pos b,
    fun _ _ _ _ _ _ _ ↦ Nat.succ_pos b⟩

section One

variable {m q L b : Nat} {C : Common.Menu m q L} (P : Suite) (I : Type) (n : Nat) (D : Source C)

def fixedKit : Kit P n m q L Unit I where
  mark _ _ := ⟨true,1⟩
  load _ := ⟨asleep P n m,1⟩
  menu _ := C
  source _ := D

theorem fixed_within (cheap : D.Within b) : (fixedKit P I n D).Within (b+1) where
  mark _ _ := Nat.succ_pos b
  load _ := Nat.succ_pos b
  watch _ := asleep_within P n m (q+1) b
  build _ r := (cheap r).trans (Nat.le_succ b)

end One

variable {m q L b : Nat → Nat} {C : Catalog m q L} (P : Nat → Suite) (I : Nat → Type)
    (bits : Nat → Nat) (D : Builders C)

def stopKits : Kits P (fun _ ↦ Unit) I bits m q (Wide.budget q) L :=
  fun z k _ ↦ ⟨fixedKit (P z) (I z) (bits z) (D z k),1⟩

theorem stop_scheme :
    scheme (stopKits P I bits D) = frozen C := rfl

theorem stop_fast (pb : PolyBound b) (cheap : BuildTime D b) :
    Fast (stopKits P I bits D) :=
  ⟨_,pb.add (PolyBound.const 1),fun z k hk _ ↦
    ⟨Nat.succ_pos _,fixed_within _ _ _ _ (cheap z k hk)⟩⟩

abbrev fixedRaw : PlainKit P (fun _ ↦ Unit) bits m q (Wide.budget q) L :=
  stopKits P (fun _ ↦ Unit) bits D

abbrev fixedFlex : TaggedKit P (fun _ ↦ Unit) bits m q (Wide.budget q) L :=
  stopKits P (fun z ↦ Tags (P z) (q z)) bits D

def each (q : Nat → Nat) : Cuts q (Wide.budget q) := fun z ↦ Partition.singles (q z)

def next (q : Nat → Nat) : Schedules (each q) := fun z ↦ Phase.Meter.singles (q z)

end Proofs.BeeKEM.Security.Live.Phase.Auto.Meter
