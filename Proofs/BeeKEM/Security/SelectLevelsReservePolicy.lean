module

public import Proofs.BeeKEM.Security.SelectLevelsReservePermit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

class Policy (U : outParam Type) (α : Type) where
  skip : α → U → Nat → Prop
  dec : ∀ a x i, Decidable (skip a x i)

export Policy (skip)

instance {α : Type} [Policy U α] (a : α) (x : U) (i : Nat) : Decidable (skip a x i) :=
  Policy.dec a x i

instance numberPolicy : Policy U (U → Nat) where
  skip a x e := e = a x
  dec a x e := Nat.decEq e (a x)

variable [DecidableEq U] {α : Type} [Policy U α] {a : α} {t : Transcript U} {c : Nat}

def Covers (a : α) (k : Nat) (t : Transcript U) :=
  ∀ x s, Query.compromise x s ∈ t.log → ∀ e ∈ s, Query.update x e ∈ t.log →
    Scan.issuedAfter t.log s x e < k → ¬ skip a x e

def Protects (a : α) (g : DAG) (qs : List (Query U)) (c : Nat) :=
  ∀ x e, 0 < e → e = tip g qs c x → skip a x e

theorem covers_tip (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) (asked : Timing.Asked t.log c) :
    Covers (tip t.dag t.log c) k t :=
  fun _ _ leak _ seen up kept ↦ away log safe asked leak seen up kept

theorem protects_tip (g : DAG) (qs : List (Query U)) (c : Nat) :
    Protects (tip g qs c) g qs c := fun _ _ _ h ↦ h

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
