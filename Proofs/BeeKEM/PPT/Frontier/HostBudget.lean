module

public import Proofs.BeeKEM.PPT.Frontier.HostMachine
public import Proofs.BeeKEM.PPT.Frontier.TreeReached
public import Proofs.BeeKEM.PPT.Frontier.InspectSize

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

namespace Host

def capacity (M Q h N : Nat) :=
  let history := ledgerBound M Q (messageBudget M Q h N) + 3
  let table := listBudget (M+1) (listBudget (Q+4) 1)
  let state := pairBudget history table
  pairBudget state (pairBudget (Q+1) (pairBudget (Inspect.logBudget M Q) 1))

@[fun_prop] theorem capacity_time {m q h n : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun arg ↦ capacity (m arg) (q arg) (h arg) (n arg)) enc encUnary := by
  have history := unary_add' (ledgerBound_time hm hq (messageBudget_time hm hq hh hn)) (.const 3)
  have table : ComputableInPolyTime
      (fun a ↦ listBudget (m a+1) (listBudget (q a+4) 1)) enc encUnary := by
    unfold listBudget
    fun_prop
  have pair {x y : A → Nat} (hx : ComputableInPolyTime x enc encUnary)
      (hy : ComputableInPolyTime y enc encUnary) :
      ComputableInPolyTime (fun a ↦ pairBudget (x a) (y a)) enc encUnary :=
    unary_add' (unary_add' (unary_mul' (.const 2) hx) (.const 1)) hy
  exact pair (pair history table) (pair (unary_add' hq (.const 1))
    (pair (Inspect.logBudget_time hm hq) (.const 1)))

variable (p : Inputs S W m q r) (b : Boxes p) (flex : Bool)

def budget (x : ReplayInput) :=
  capacity (m (param x)) (q (param x)) (Varying.height q (param x)) (cache p b flex x).length

theorem budget_time : ComputableInPolyTime (budget p b flex) replayEncoding encUnary :=
  capacity_time (p.size.members.comp param_time) (p.size.queries.comp param_time)
    (p.size.height.comp param_time) (length_bits.comp (cache_time p b flex))

theorem polynomial_space :
    ∃ space : Nat → Nat, PolynomiallyBounded space ∧
      ∀ x, budget p b flex x ≤ space (replaySize x) := by
  obtain ⟨c,d,bound⟩ := (budget_time p b flex).polyBounded_length.exists_le
  refine ⟨fun n ↦ c * (n+1)^d, by fun_prop, fun x ↦ ?_⟩
  simpa only [TreeStack.size_unary, replaySize] using bound x

variable {p flex} {L : Nat → Nat} {t : Ticket m q r L} {v : t.Scene P bits}
    {R : Mask (m t.z) (q t.z)} {w : Word}

theorem Matches.size (ok : Matches p flex t v R w) (b : Boxes p)
    {s : Public.State (User (m t.z)) (P t.z)} {i : Nat} {log : List (Query (User (m t.z)))}
    {win : Bool} (reach : t.reached S (flavor S flex t.z) v R s i log win)
    (le : log.length ≤ q t.z + 1) :
    (hostWord (stateCode W t.z (q t.z) s) i (logCode log) win).length ≤
      budget p b flex (t.replay R w) := by
  have history := reached_ledger W (Host.cache p b flex (t.replay R w)).length
    (by rw [ok.cache b]) reach le
  have data := Inspect.reached_size reach le
  have cnt : (unaryWord i).length ≤ q t.z+1 := by rw [unaryWord_length]; exact data.2
  have flag : (flagCode win).length ≤ 1 := by cases win <;> decide
  exact pairBudget_le (pairBudget_le history (usedCode_length (Q := q t.z) s.2))
    (pairBudget_le cnt (pairBudget_le data.1 flag))

end Host

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
