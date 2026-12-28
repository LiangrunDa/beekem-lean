module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveController

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter

open Cost (Tick)
open Compile (Program)

variable {P : Suite} {X I σ : Type} {m q h k L M d u p : Nat}
    {J : X → Design m q k L M} (V : ∀ i, Program (J i))

def compare (F : Mask m q) (log : List (Field m q)) : Tick Bool :=
  Cost.every log fun a ↦ ⟨a.allowed F,5⟩

theorem compare_value (F : Mask m q) (log : List (Field m q)) :
    (compare F log).value = true ↔ ∀ a ∈ log, a.allowed F = true := by
  simp only [compare,Cost.every_true]

theorem compare_steps (F : Mask m q) {log : List (Field m q)} (short : log.length ≤ d) :
    (compare F log).steps ≤ Cost.scanBound d 5 :=
  Cost.every_steps short (fun _ _ ↦ le_rfl)

def audit (result : X × List (Field m q)) : Tick Bool :=
  Cost.every (List.finRange L) fun r ↦
    let mask := (V result.1).build r
    let pass := compare mask.value result.2
    ⟨pass.value,mask.steps + pass.steps + 4⟩

theorem audit_value (result : X × List (Field m q)) :
    (audit V result).value = Decision.check J result := by
  apply Bool.eq_iff_iff.mpr
  simp only [audit,Cost.every_true,List.mem_finRange,forall_true_left,
    Program.build_value,compare_value,Decision.check_iff]
  exact ⟨fun ok a ha r ↦ ok r a ha, fun ok r a ha ↦ ok a ha r⟩

def auditCost (L d p : Nat) := Cost.scanBound L (p + Cost.scanBound d 5 + 4)

theorem audit_steps {result : X × List (Field m q)}
    (short : result.2.length ≤ d) (limit : ∀ i, (V i).Within p) :
    (audit V result).steps ≤ auditCost L d p :=
  Cost.every_steps List.length_finRange.le fun r _ ↦
    Nat.add_le_add_right (Nat.add_le_add ((limit result.1).build r)
      (compare_steps _ short)) 4

theorem audit_poly {L d p : Nat → Nat} (pl : PolyBound L) (pd : PolyBound d)
    (pp : PolyBound p) : PolyBound (fun z ↦ auditCost (L z) (d z) (p z)) :=
  Cost.scan_poly pl ((pp.add (Cost.scan_poly pd (PolyBound.const 5))).add (PolyBound.const 4))

variable (C : Controller P m q h I X σ) {w : Inputs P m q h} (R : Reader w)
    (d : Nat) (input : I)

def certify : Tick (Option X) :=
  let result := C.run R d input
  let pass := audit V result.value
  ⟨if pass.value then some result.value.1 else none,result.steps + pass.steps + 4⟩

theorem certify_value :
    (certify V C R d input).value = Decision.certified J (C.tree d input) w := by
  simp only [certify,audit_value,Controller.run_value,Decision.certified]

theorem certify_iff (i : X) :
    (certify V C R d input).value = some i ↔
      (C.run R d input).value.1 = i ∧
      ∀ a ∈ (C.run R d input).value.2, ∀ r, a.allowed ((J i).mask r) = true := by
  rw [certify_value, Decision.certified_iff, Controller.run_value, Decision.check_iff]
  exact ⟨fun ⟨pass,eq⟩ ↦ ⟨eq,eq ▸ pass⟩,fun ⟨eq,pass⟩ ↦ ⟨eq.symm ▸ pass,eq⟩⟩

def certifyCost (h L d u p : Nat) := Controller.runCost h d u + auditCost L d p + 4

theorem certify_steps (cheap : R.Within) (single : C.Within u) (limit : ∀ i, (V i).Within p) :
    (certify V C R d input).steps ≤ certifyCost h L d u p :=
  Nat.add_le_add_right (Nat.add_le_add (C.run_steps R input cheap single)
    (audit_steps V (C.run_length R d input) limit)) 4

theorem certify_poly {h L d u p : Nat → Nat} (ph : PolyBound h) (pl : PolyBound L)
    (pd : PolyBound d) (pu : PolyBound u) (pp : PolyBound p) :
    PolyBound (fun z ↦ certifyCost (h z) (L z) (d z) (u z) (p z)) :=
  ((Controller.run_poly ph pd pu).add (audit_poly pl pd pp)).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter
