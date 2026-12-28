module

public import Proofs.BeeKEM.Security.PhaseLearningRecords
public import Proofs.BeeKEM.Security.PhaseCostLearningLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

section

variable {m q : Nat} (P : Suite) (h : Nat) (M : Mask m q)

def cached {D : Mask m q} (eq : M = D) : Code (Rule.constant P h D) where
  initial u _ := ⟨M.initial u,1⟩
  read s _ _ _ := ⟨M.row s,1⟩
  initial_value u _ := congrArg (fun x ↦ x.initial u) eq
  read_value s _ _ _ := congrArg (fun x ↦ x.row s) eq

theorem cached_within {D : Mask m q} (eq : M = D) {p : Nat} (pos : 1 ≤ p) :
    (cached P h M eq).Within p :=
  ⟨fun _ _ ↦ pos,fun _ _ _ _ _ _ ↦ pos⟩

end

variable {bits m q N w : Nat → Nat} {F : Records bits m q N w}

structure TraceCode (F : Records bits m q N w) where
  draw : ∀ z, Nat → Seeds bits q N z → Fin (w z) → Tick (Transcript (User (m z)))
  correct : ∀ z k d i, (draw z k d i).value = F z k d i

def TraceCode.price (V : TraceCode F) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d i,
    (V.draw z k d i).steps ≤ p z ∧
    (F z k d i).log.length ≤ q z+1 ∧ ViewBound (F z k d i).log (q z+1)

variable (P : Nat → Suite) (h : Nat → Nat) (V : TraceCode F)

def traceCode : BasicCode (fromTrace P h F) :=
  fun z k d i ↦
    let t := V.draw z k d i
    let M := close (q z) t.value
    let c := cached (P z) (h z) M.value
      ((close_value (q z) t.value).trans (congrArg (Learning.least (q z)) (V.correct z k d i)))
    ⟨c,t.steps+M.steps+4⟩

def traceBound (m q p : Nat) := p + closeBound m q (q+1) + 4

theorem trace_poly {p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ traceBound (m z) (q z) (p z)) :=
  (pp.add (close_poly pm pq (pq.add (PolyBound.const 1)))).add (PolyBound.const 4)

theorem trace_fast (pm : PolyBound m) (pq : PolyBound q) (ready : V.price) :
    BasicFast (traceCode P h V) := by
  obtain ⟨p,pp,limit⟩ := ready
  refine ⟨_,trace_poly pm pq pp,?_⟩
  intro z k hk d i
  obtain ⟨cost,len,views⟩ := limit z k hk d i
  rw [← V.correct] at len views
  refine ⟨Nat.add_le_add_right (Nat.add_le_add cost (close_steps _ _ len views)) 4,?_⟩
  have one : 1 ≤ traceBound (m z) (q z) (p z) := by unfold traceBound; omega
  exact ⟨fun _ _ ↦ one,fun _ _ _ _ _ _ ↦ one⟩

theorem tagged_fast (pm : PolyBound m) (pq : PolyBound q) (ready : V.price) :
    TaggedFast (lifted (traceCode P h V)) := lifted_fast (trace_fast P h V pm pq ready)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
