module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireCount

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire
variable {α β γ : Type} {Q M : ℕ} {fn : Word → Read M} {xs ys : List Word}

def Passed (fn : Word → Read M) (xs : List Word) :=
  ∀ w ∈ xs, (fn w).message.isSome = true

def Stop (fn : Word → Read M) (xs used : List Word) (success : Bool) :=
  if success then Passed fn xs ∧ used = xs
  else ∃ before w after, xs = before ++ w::after ∧ Passed fn before ∧
    (fn w).message = none ∧ used = before ++ [w]

def Measured (fn : Word → Read M) (xs : List Word) (r : Counted α) : Prop :=
  ∃ used, Stop fn xs used r.value.isSome ∧
    r.steps = spending (fun w ↦ (fn w).ticks) used ∧
    r.calls = spending (fun w ↦ (fn w).checks) used

theorem Passed.append (a : Passed fn xs) (b : Passed fn ys) : Passed fn (xs ++ ys) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (a w) (b w)

theorem Measured.change {r : Counted α} (a : Measured fn xs r) (f : α → β) :
    Measured fn xs (r.change f) := by
  simpa only [Measured,Counted.change,Option.isSome_map] using a

theorem Measured.next {r : Counted α} {job : α → Counted β}
    (a : Measured fn xs r) (b : ∀ t, Measured fn ys (job t)) :
    Measured fn (xs ++ ys) (r.next job) := by
  obtain ⟨us,stop,steps,calls⟩ := a
  rw [Counted.next]
  cases result : r.value with
  | none =>
    simp only [Stop,result,Option.isSome_none,Bool.false_eq_true,ite_false] at stop
    obtain ⟨before,w,after,eq,yes,no,used⟩ := stop
    refine ⟨us,?_,steps,calls⟩
    simp only [Stop,Option.isSome_none,Bool.false_eq_true,ite_false]
    exact ⟨before,w,after ++ ys,by rw [eq,List.append_assoc,List.cons_append],yes,no,used⟩
  | some t =>
    simp only [Stop,result,Option.isSome_some,ite_true] at stop
    obtain ⟨yes,equ⟩ := stop
    subst us
    obtain ⟨vs,last,st,ca⟩ := b t
    refine ⟨xs ++ vs,?_,?_,?_⟩
    · change Stop fn (xs ++ ys) (xs ++ vs) (job t).value.isSome
      unfold Stop at last ⊢
      split at last
      · rename_i full
        rw [ite_eq_left full]
        exact ⟨yes.append last.1,congrArg (xs ++ ·) last.2⟩
      · rename_i short
        rw [ite_eq_right short]
        obtain ⟨before,w,after,eq,prior,no,used⟩ := last
        exact ⟨xs ++ before,w,after,by rw [eq,List.append_assoc],yes.append prior,no,
          by rw [used,List.append_assoc]⟩
    · simp only [steps,st,spending,List.map_append,List.sum_append]
    · simp only [calls,ca,spending,List.map_append,List.sum_append]

theorem pure_measured (fn : Word → Read M) (a : α) :
    Measured fn [] (⟨some a,0,0⟩ : Counted α) :=
  ⟨[],⟨fun _ h ↦ by contradiction,rfl⟩,rfl,rfl⟩

theorem first_measured (fn : Word → Read M) (w : Word) :
    Measured fn [w] (takeOne fn w) := by
  refine ⟨[w],?_,by simp [takeOne,spending],by simp [takeOne,spending]⟩
  change Stop fn [w] [w] (fn w).message.isSome
  cases msg : (fn w).message with
  | none => exact ⟨[],w,[],rfl,fun _ h ↦ by contradiction,msg,rfl⟩
  | some v => exact ⟨by simp [Passed,msg],rfl⟩

end BeeKEMVariants.Dynamic.D1ReadWire
