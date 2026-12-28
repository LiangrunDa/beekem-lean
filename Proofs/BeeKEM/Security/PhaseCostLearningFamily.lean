module

public import Proofs.BeeKEM.Security.PhaseCostLearningRule
public import Proofs.BeeKEM.Security.PhaseCostRandomBound
public import Proofs.BeeKEM.Security.PhaseLearningFamily
public import Proofs.BeeKEM.Security.LotteryCostRetryPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open ByKey (Audit)
open Randomize.Meter (Mode Bit RawGenerators FlexGenerators RawFast FlexFast)

variable {P : Nat → Suite} {bits m q h N w t p : Nat → Nat}
    {C : Audit bits q N} {both : Bool}

abbrev BasicCode (R : Basic P bits m q h N w) :=
  ∀ z k d, Source (R z k d)

abbrev TaggedCode (R : Tagged P bits m q h N w) :=
  ∀ z k d a, Source (R z k d a)

def BasicFast {R : Basic P bits m q h N w} (V : BasicCode R) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d, Within (V z k d) (p z)

def TaggedFast {R : Tagged P bits m q h N w} (V : TaggedCode R) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d a, Within (V z k d a) (p z)

def lifted {R : Basic P bits m q h N w} (V : BasicCode R) : TaggedCode (Learning.lift R) :=
  fun z k d _ ↦ V z k d

theorem lifted_fast {R : Basic P bits m q h N w} {V : BasicCode R}
    (cheap : BasicFast V) : TaggedFast (lifted V) := by
  obtain ⟨p,pp,fee⟩ := cheap
  exact ⟨p,pp,fun z k hk d _ ↦ fee z k hk d⟩

theorem short_size (sw : Short w) (pt : PolyBound t) : Short (size w t) :=
  Lottery.Retry.Compile.short_pow sw pt

variable (pw : ∀ z, 0 < w z) (pt : ∀ z, 0 < t z)

def raw {R : Basic P bits m q h N w} (V : BasicCode R) :
    RawGenerators (size w t) (Learning.original R pw pt) :=
  fun z k i d ↦ ⟨routine (pw z) i (V z k d) (pt z),4⟩

def flex {R : Tagged P bits m q h N w} (V : TaggedCode R) :
    FlexGenerators (size w t) (Learning.tagged R pw pt) :=
  fun z k i d ↦ ⟨fun a ↦ ⟨routine (pw z) i (V z k d a) (pt z),4⟩,4⟩

theorem raw_fast {R : Basic P bits m q h N w} {V : BasicCode R}
    (pq : PolyBound q) (cost : PolyBound t) (cheap : BasicFast V) : RawFast (raw pw pt V) := by
  obtain ⟨p,pp,fee⟩ := cheap
  refine ⟨_,price_poly pq cost pp,?_⟩
  intro z k hk i d
  exact ⟨by change 4 ≤ price (q z) (t z) (p z); unfold price; omega,
    routine_within _ _ _ _ (fee z k hk d)⟩

theorem flex_fast {R : Tagged P bits m q h N w} {V : TaggedCode R}
    (pq : PolyBound q) (cost : PolyBound t) (cheap : TaggedFast V) :
    FlexFast (flex pw pt V) := by
  obtain ⟨p,pp,fee⟩ := cheap
  refine ⟨_,price_poly pq cost pp,?_⟩
  intro z k hk i d
  have rate : 4 ≤ price (q z) (t z) (p z) := by unfold price; omega
  exact ⟨rate,fun a ↦ ⟨rate,routine_within _ _ _ _ (fee z k hk d a)⟩⟩

structure AuditCode (C : Audit bits q N) where
  read : ∀ z, Nat → Seeds bits q N z → Tick Bool
  correct : ∀ z k d, (read z k d).value = C z k d

def AuditCode.Fast (D : AuditCode C) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d, (D.read z k d).steps ≤ p z

inductive Checks (C : Audit bits q N) : Bool → Type
  | silent (disabled : C = fun _ _ _ ↦ false) : Checks C false
  | audit (D : AuditCode C) : Checks C true

namespace Checks

def Fast : {both : Bool} → Checks C both → Prop
  | _, .silent _ => True
  | _, .audit D => D.Fast

def mode (u : Nat → Nat) : {both : Bool} → Checks C both → Mode u (fun _ ↦ C) both
  | _, .silent _ => .score
  | _, .audit D => .audit ⟨fun z k _ d ↦ D.read z k d,fun z k _ d ↦ D.correct z k d⟩

theorem cheap {X : Checks C both} (u : Nat → Nat) (ok : X.Fast) : (X.mode u).Fast := by
  cases X with
  | silent => exact Mode.score_fast
  | audit D =>
    obtain ⟨p,pp,fee⟩ := ok
    exact Mode.audit_fast _ pp (fun z k hk _ d ↦ fee z k hk d)

def off (bits q N : Nat → Nat) : Checks (bits := bits) (q := q) (N := N)
    (fun _ _ _ ↦ false) false := .silent rfl

def on (bits q N : Nat → Nat) : Checks (bits := bits) (q := q) (N := N)
    (fun _ _ _ ↦ true) true := .audit ⟨fun _ _ _ ↦ ⟨true,1⟩,fun _ _ _ ↦ rfl⟩

theorem off_fast (bits q N : Nat → Nat) : (off bits q N).Fast := trivial

theorem on_fast (bits q N : Nat → Nat) : (on bits q N).Fast :=
  ⟨_,PolyBound.const 1,fun _ _ _ _ ↦ le_rfl⟩

end Checks

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
