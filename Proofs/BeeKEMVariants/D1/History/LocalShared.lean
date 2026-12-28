module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedStream

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable {d : ℕ}

theorem build_accepts (d k : ℕ) :
    Accepted (Ledger.init (population d k).root) (build d k) :=
  prepared_ok _ _

theorem build_box (d k : ℕ) :
    let t := execute (population d k) (build d k)
    let K := (agenda d k).common (reader d k)
    t.hist.inbox (recipient d k) = K ∧
    (∀ i, (agenda d k).common i ⊆ K) ∧
    (∀ j, (agenda d k).old j ∉ K) ∧
    (∀ i : Fin (columns d k), number (w := 2*d) i ∉ K) := by
  refine ⟨old_box (agenda d k) (table d k) _,fun i ↦ agenda_monotone d k (top i),
    ((agenda d k).waiting (reader d k)).stock.free,?_⟩
  intro i h
  exact not_included (agenda d k) i (reader d k) ∅ (Finset.mem_union_left _ h)

theorem build_row (d k : ℕ) (f : Probe.Row d k) (b : Probe.Bits k) :
    let t := execute (population d k) (build d k)
    let i := code f b
    let j := number (w := 2*d) i
    t.index ((population d k).a i) ((agenda d k).num i) = some j ∧
      t.hist.event j = .update ((population d k).a i) ∧
      t.hist.dag.past j = (agenda d k).common i ∪ (labels f b).map (agenda d k).old := by
  have row := (prepared_row (agenda d k) (table d k) (code f b)).2
  exact ⟨row.index,row.event,by rw [← table_at f b]; exact row.past⟩

theorem process (d k : ℕ) (y : Probe.Bits d) :
    (privateSteps d k y).length = d ∧
    Accepted (Ledger.init (population d k).root) (build d k ++ privateSteps d k y) ∧
    state d k y = Ledger.run (execute (population d k) (build d k)) (privateSteps d k y) ∧
    (state d k y).hist.inbox (recipient d k) = (agenda d k).common (reader d k) ∪
      (choicesOf y).toFinset.map (agenda d k).old := by
  refine ⟨?_,late_ok _ _ _ _ (choice_distinct y),station_eq ..,late_box _ _ _ _ (choice_distinct y)⟩
  rw [privateSteps,fetch,List.length_map,choice_count]

theorem counts (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    let r := columns d k
    let qs := build d k ++ privateSteps d k y ++ [lookup d k f b]
    qs.length = 3+13*d+13*r+mass (table d k) ∧
    qs.length ≤ 3+13*d+(13+k)*r ∧
    (execute (population d k) qs).hist.seen.card = 1+8*d+7*r ∧
    ∀ init, List.IsPrefix init qs → Small (execute (population d k) init).hist := by
  have run := actual d k y f b
  have eq := script_length (agenda d k) (table d k) (reader d k) (choicesOf y) (code f b)
  rw [choice_count] at eq
  have seen := run.count
  have := table_mass d k
  dsimp only
  change (script (agenda d k) (table d k) (reader d k) (choicesOf y) (code f b)).length = _ ∧
    (script (agenda d k) (table d k) (reader d k) (choicesOf y) (code f b)).length ≤ _ ∧ _
  rw [eq,Nat.add_mul]
  refine ⟨by omega,by omega,seen.trans ?_,run.small⟩
  omega

end BeeKEMVariants.Dynamic.D1LocalShared
