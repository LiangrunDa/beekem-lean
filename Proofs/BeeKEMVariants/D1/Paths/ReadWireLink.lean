module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireIncrement

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire
variable {α β γ : Type} {Q M : ℕ} {fn : Word → Read M} {xs ys : List Word}

def Link (prev next : Counted (Station Q M Word β Word))
    (run : Option (Result Q M β)) :=
  (run.bind fun ans ↦ ans.output.map Prod.fst) = next.value ∧
    run.isSome = prev.value.isSome ∧
    next.calls = prev.calls + (run.map Result.checks).getD 0 ∧
    next.steps + (if run.isSome then 6 else 0) =
      prev.steps + (run.map Result.ticks).getD 0

theorem link (prev next : Counted (Station Q M Word β Word))
    {run : Option (Result Q M β)} {s t : Station Q M Word β Word}
    {ans : Result Q M β} {pass : Bool} {r : Meter} {ticks L : ℕ}
    (old : prev.value.isSome = true → prev.value = some s)
    (new : next.value.isSome = true → next.value = some t)
    (inc : (next.value.isSome = true ↔ prev.value.isSome = true ∧ pass = true) ∧
      next.steps = prev.steps + (if prev.value.isSome then ticks else 0) ∧
      next.calls = prev.calls + (if prev.value.isSome then 1 else 0))
    (ready : prev.value = some s → run = some ans)
    (missing : prev.value = none → run = none)
    (work : Runs ans pass L s t r)
    (fee : ans.ticks = ticks + 6) : Link prev next run := by
  by_cases has : prev.value.isSome = true
  · have performed := ready (old has)
    have value : next.value = if pass then some t else none := by
      split
      · rename_i ok
        exact new (inc.1.mpr ⟨has,ok⟩)
      · rename_i no
        have bad : ¬ next.value.isSome = true := fun h ↦ no (inc.1.mp h).2
        simpa using bad
    rw [Link,performed]
    refine ⟨?_,has.symm,?_,?_⟩
    · rw [Option.bind_some,work.output,value]
      cases pass <;> rfl
    · simp only [Option.map_some,Option.getD_some,work.checks,inc.2.2,ite_eq_left has]
    · simp only [Option.map_some,Option.getD_some,Option.isSome_some,ite_true,fee,
        inc.2.1,ite_eq_left has,Nat.add_assoc]
  · have none : prev.value = Option.none := by simpa using has
    have bad : ¬ next.value.isSome = true := fun h ↦ has (inc.1.mp h).1
    have later : next.value = Option.none := by simpa using bad
    simp only [Link,missing none,later,inc.2.1,inc.2.2,none,Option.isSome_none,
      Option.bind_none,Option.map_none,Option.getD_none,Bool.false_eq_true,ite_false,and_self]

end BeeKEMVariants.Dynamic.D1ReadWire
