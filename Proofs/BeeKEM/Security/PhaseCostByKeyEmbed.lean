module

public import Proofs.BeeKEM.Security.PhaseCostByKeyFamily
public import Proofs.BeeKEM.Security.PhaseByKeyAverage
public import Proofs.BeeKEM.Security.PhaseGroupedAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)

open MeasureTheory SingleChallenge Batch.Path
open Phase.Auto (Cuts)

namespace Embed

section Single

variable {m q B p : Nat}

def policy (P : Suite) (h : Nat) (D : Pack.Block m q B) : Policy P m q h B where
  pos := D.pos
  slice := D.slice
  causal := D.causal
  use := D.use
  initial i u _ := D.table.initial i u
  read i s _ _ := D.table.read i s

theorem profile (P : Suite) (h : Nat) (D : Pack.Block m q B) :
    Policy.profile (fun _ ↦ policy P h D) = fun _ ↦ D := rfl

def routine (P : Suite) (h : Nat) {D : Pack.Block m q B} (V : Pack.Meter.UnitCode D) :
    Routine (policy P h D) where
  slice := V.slice
  use := V.use
  initial i u _ := V.table.initial i u
  read i s _ _ := V.table.read i s
  initial_value i u _ := V.table.initial_value i u
  read_value i s _ _ := V.table.read_value i s

theorem routine_within (P : Suite) (h : Nat) {D : Pack.Block m q B}
    {V : Pack.Meter.UnitCode D} (ok : V.Within p) : (routine P h V).Within p :=
  ⟨ok.slice,ok.use,fun i u _ ↦ ok.table.initial i u,fun i s _ _ ↦ ok.table.read i s⟩

end Single

variable {bits m q N B : Nat → Nat}

def scheme (P : Nat → Suite) (h : Nat → Nat) (U : Grouped.Scheme bits m q N B) :
    ByKey.Original P bits m q h N B := fun z k d ↦ policy (P z) (h z) (U z k d)

def generators (P : Nat → Suite) (h : Nat → Nat)
    {U : Grouped.Scheme bits m q N B} (V : Grouped.Meter.Generators U) :
    RawGenerators (scheme P h U) :=
  fun z k d ↦
    let y := V z k d
    ⟨routine (P z) (h z) y.value,y.steps⟩

theorem fast (P : Nat → Suite) (h : Nat → Nat) {U : Grouped.Scheme bits m q N B}
    {V : Grouped.Meter.Generators U} (ok : Grouped.Meter.Fast V) :
    RawFast (generators P h V) := by
  obtain ⟨p,pp,fee⟩ := ok
  exact ⟨p,pp,fun z k hk d ↦ ⟨(fee z k hk d).1,routine_within _ _ (fee z k hk d).2⟩⟩

theorem derived_fast (P : Nat → Suite) (h : Nat → Nat) {U : Grouped.Scheme bits m q N B}
    {V : Grouped.Meter.Generators U} (ok : Grouped.Meter.Fast V) :
    FlexFast (lifted (generators P h V)) :=
  lifted_fast _ (fast P h ok)

variable {P : Nat → Suite} {h : Nat → Nat} (J : Cuts q N) (U : Grouped.Scheme bits m q N B)

theorem reads (h : Nat → Nat) (A : Derived.Actors P bits m q) :
    Reads J (ByKey.lift (scheme P h U)) A ↔ Grouped.Reads J U A := Iff.rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

theorem error :
    stageError J (ByKey.lift (scheme P h U)) hh K e S f A = Grouped.stageError J U hh K e S f A :=
  rfl

theorem miss :
    stageMiss J (ByKey.lift (scheme P h U)) hh K e S f A = Grouped.stageMiss J U hh K e S f A :=
  rfl

theorem scored :
    stageScored J (ByKey.lift (scheme P h U)) hh K e S f A = Grouped.stageScored J U hh K e S f A :=
  rfl

theorem rare_error :
    RareError J (ByKey.lift (scheme P h U)) hh K e S f A ↔ Grouped.RareError J U hh K e S f A :=
  Iff.rfl

theorem low :
    Low J (ByKey.lift (scheme P h U)) hh K e S f A ↔ Grouped.Low J U hh K e S f A :=
  Iff.rfl

theorem rare_scored :
    RareScored J (ByKey.lift (scheme P h U)) hh K e S f A ↔ Grouped.RareScored J U hh K e S f A :=
  Iff.rfl

end Embed

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter
