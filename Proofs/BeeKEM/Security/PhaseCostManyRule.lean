module

public import Proofs.BeeKEM.Security.PhaseLearningManyRule
public import Proofs.BeeKEM.Security.PhaseCostTwoFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Cost (Tick)
open HeldOut (Trace)
open Learning.Meter (TraceCode)
open Lottery (Short)

abbrev Rules (bits m q N W : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Rule (m z) (q z) (W z)

namespace Meter

variable {m q W : Nat}
structure Program (R : Rule m q W) where
  field : Feature.Program R.field
  run : (k n : Nat) → (Fin n → Trace m) → Fin n → Fin n → Tick Bool
  correct : ∀ k n Y a b, (run k n Y a b).value = R.edge k n Y a b

structure Program.Within {R : Rule m q W} (D : Program R) (k n p : Nat) : Prop where
  field : D.field.Within p
  run : ∀ Y : Fin n → Trace m, TraceCode.Sized q Y →
    ∀ a b, (D.run k n Y a b).steps ≤ p

variable {bits m q N W : Nat → Nat} {R : Rules bits m q N W}

abbrev Programs (R : Rules bits m q N W) := ∀ z k d, Tick (Program (R z k d))

def Ready (V : Programs R) : Prop :=
  ∀ n, PolyBound n → ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d,
    (V z k d).steps ≤ p z ∧ (V z k d).value.Within k (n z) (p z)

abbrev Build (m q W : Nat → Nat) := ∀ z, Feature (m z) (q z) (W z) → Rule (m z) (q z) (W z)

def rules (C : Build m q W) (F : Fields bits m q N W) : Rules bits m q N W :=
  fun z k d ↦ C z (F z k d)

structure Compiler (C : Build m q W) where
  make : ∀ z {f}, Feature.Program f → Program (C z f)
  poly : ∀ n p, PolyBound n → PolyBound p → ∃ b, PolyBound b ∧
    ∀ z {f} (D : Feature.Program f) (k : Nat),
      D.Within (p z) → (make z D).Within k (n z) (b z)

variable {C : Build m q W} {F : Fields bits m q N W}

def Compiler.programs (A : Compiler C) (V : BatchFit.Programs F) : Programs (rules C F) :=
  fun z k d ↦ ⟨A.make z (V z k d).value,(V z k d).steps+1⟩

theorem Compiler.ready (A : Compiler C) {V : BatchFit.Programs F}
    (ok : Greedy.Meter.Ready V) : Ready (A.programs V) := by
  obtain ⟨p,pp,field⟩ := ok
  intro n pn
  obtain ⟨b,pb,cap⟩ := A.poly n p pn pp
  refine ⟨_,(pp.add (PolyBound.const 1)).add pb,?_⟩
  intro z k hk d
  obtain ⟨time,fast⟩ := field z k hk d
  have bound := cap z _ k fast
  exact ⟨(Nat.add_le_add_right time 1).trans (Nat.le_add_right _ _),
    fun s xs l v ↦ (bound.field s xs l v).trans (Nat.le_add_left _ _),
    fun Y len i j ↦ (bound.run Y len i j).trans (Nat.le_add_left _ _)⟩

end Meter

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many
