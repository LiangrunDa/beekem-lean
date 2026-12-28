module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveRepair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet.Factory

variable {P : Suite} {m q h L p : Nat} {I σ : Type} (F : Factory P m q h L I σ)

def repair (d : Nat) : Factory P m q h L I (σ × List (Field m q)) where
  start input :=
    let s := F.start input
    ⟨(s.value,[]),s.steps+2⟩
  query state :=
    let cmd := F.query state.1
    ⟨cmd.value,cmd.steps+1⟩
  next state a b :=
    let s := F.next state.1 a b
    ⟨(s.value,a :: state.2),s.steps+4⟩
  output state := (F.output state.1).repair d state.2

theorem repair_steps (d : Nat) (cheap : F.Within p) :
    (F.repair d).Within (Builder.repairCost d p) := by
  have le : p+4 ≤ Builder.repairCost d p := by unfold Builder.repairCost; omega
  exact ⟨fun input ↦ (Nat.add_le_add (cheap.start input) (by decide : 2 ≤ 4)).trans le,
    fun s ↦ (Nat.add_le_add (cheap.query s.1) (by decide : 1 ≤ 4)).trans le,
    fun s a b ↦ (Nat.add_le_add_right (cheap.next s.1 a b) 4).trans le,
    fun s ↦ (F.output s.1).repair_steps d s.2 (cheap.output s.1)⟩

theorem finish_length (w : Inputs P m q h) (d : Nat) (s : σ) :
    (F.finish w d s).2.length ≤ d := by
  induction d generalizing s with
  | zero => exact le_rfl
  | succ d ih =>
    rw [finish]
    cases (F.query s).value with
    | none => exact Nat.zero_le _
    | some => exact Nat.succ_le_succ (ih _)

theorem finish_repair (w : Inputs P m q h) (d fuel : Nat) (s : σ) (log : List (Field m q)) :
    (F.repair d).finish w fuel (s,log) =
      let ans := F.finish w fuel s
      ((ans.1,ans.2.reverse ++ log),ans.2) := by
  induction fuel generalizing s log with
  | zero => rfl
  | succ fuel ih =>
    rw [finish, finish]
    simp only [repair] at ih ⊢
    cases (F.query s).value with
    | none => rfl
    | some => simp only [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

variable (d : Nat) (input : I) (w : Inputs P m q h)

theorem result_repair :
    (F.repair d).result d input w =
      (((F.result d input w).1,(F.result d input w).2.reverse),(F.result d input w).2) := by
  simpa only [result,repair,List.append_nil] using F.finish_repair w d d (F.start input).value []

theorem final_repair :
    (F.repair d).final d input w =
      (F.final d input w).repair d (F.result d input w).2.reverse := by
  rw [final,result_repair]
  rfl

theorem mask_repair (r : Fin L) :
    ((F.repair d).final d input w).menu.mask r =
      repairMask (F.result d input w).2 ((F.final d input w).menu.mask r) := by
  have short : (F.result d input w).2.reverse.length ≤ d :=
    List.length_reverse.le.trans (F.finish_length w d _)
  rw [final_repair,Builder.repair_mask _ short]
  simp only [repairMask,List.mem_reverse]

theorem access_repair :
    ((F.repair d).final d input w).access = (F.final d input w).access := by
  rw [final_repair,Builder.repair_access]

theorem permitted_repair {M : Mask m q} (ok : Compatible (F.result d input w).2 M) :
    (F.repair d).permitted d input w := by
  intro a mem r
  rw [result_repair] at mem
  rw [mask_repair]
  exact ok.repaired _ a mem

theorem survives (r : Fin L)
    (ok : Compatible (F.result d input w).2 ((F.final d input w).menu.mask r)) :
    ((F.repair d).final d input w).menu.mask r = (F.final d input w).menu.mask r := by
  rw [mask_repair,ok.unchanged]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet.Factory
