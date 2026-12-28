module

public import Proofs.BeeKEM.Security.PhaseCostGreedy
public import Proofs.BeeKEM.Security.PhaseCostTeachCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Cost (Tick)
open Lottery (Short)
open Teach.Meter (Catalog)

abbrev Fields (bits m q N W : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Feature (m z) (q z) (W z)

variable {bits m q N B W : Nat → Nat} {F : Fields bits m q N W}

abbrev Programs (F : Fields bits m q N W) :=
  ∀ z k d, Tick (Feature.Program (F z k d))

def Greedy.plans (F : Fields bits m q N W) (pos : ∀ z, 0 < B z) :
    BatchFit.Plans bits m q N B W :=
  fun z k d ↦ Greedy.plan (F z k d) (pos z)

namespace Greedy.Meter

def Ready (V : Programs F) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d,
    (V z k d).steps ≤ p z ∧ (V z k d).value.Within (p z)

def codes (V : Programs F) (pos : ∀ z, 0 < B z) : BatchFit.Meter.Codes (plans F pos) :=
  fun z k d ↦
    let D := V z k d
    ⟨algorithm D.value (pos z),D.steps+1⟩

theorem fast (V : Programs F) (pos : ∀ z, 0 < B z)
    (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) (pW : Short W)
    (ready : Ready V) : BatchFit.Meter.Fast (codes V pos) := by
  obtain ⟨p,pp,feature⟩ := ready
  intro t pt
  refine ⟨_,bound_poly pm pq pt pB pW pp,?_⟩
  intro z k hk d
  obtain ⟨read,charged⟩ := feature z k hk d
  exact ⟨Nat.add_le_add read (Nat.le_add_right _ _),
    algorithm_within _ (pos z) k (t z) charged⟩

variable {b : Nat → Nat} (C : Catalog m q b W) (bits N : Nat → Nat)

def fields : Fields bits m q N W := fun z _ _ ↦ C.field z

def programs : Programs (fields C bits N) := fun z _ _ ↦ ⟨C.program z,1⟩

theorem catalog_ready (ready : C.Ready) : Ready (programs C bits N) := by
  obtain ⟨_,p,_,pp,_,price⟩ := ready
  refine ⟨_,pp.add (PolyBound.const 1),?_⟩
  exact fun z _ _ _ ↦ ⟨Nat.le_add_left _ _,fun s xs l v ↦
    (price z s xs l v).trans (Nat.le_add_right _ _)⟩

theorem catalog_fast (pos : ∀ z, 0 < B z)
    (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) (pW : Short W)
    (ready : C.Ready) : BatchFit.Meter.Fast (codes (programs C bits N) pos) :=
  fast _ pos pm pq pB pW (catalog_ready C bits N ready)

end Greedy.Meter

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
