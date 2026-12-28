module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space.Stack

open HistoryPull

variable {V P : Type} [DecidableEq V] {G : Graph V} {v : V}
    {z t : Cursor V} {capacity level : ℕ}

inductive Fits (G : Graph V) (capacity : ℕ) : ℕ → List V → Cursor V → Prop
  | empty (z : Cursor V) (h : ℕ) (balanced : z.closed.length+h = z.entered.length)
      (room : z.entered.length ≤ capacity) : Fits G capacity h [] z
  | check {v : V} {vs : List V} {z : Cursor V} {h : ℕ}
      (balanced : z.closed.length+h = z.entered.length)
      (room : z.entered.length ≤ capacity) (stack : h+1 ≤ capacity+1)
      (recurse : z.done v = false → Fits G capacity (h+1) (G.refs v) (enter z v))
      (next : Fits G capacity h vs (visit G ⟨v⟩ z)) : Fits G capacity h (v::vs) z

theorem traced (G : Graph V) (vs : List V) (z : Cursor V) :
    z.entered.length ≤ (children G vs z).entered.length ∧
    (children G vs z).closed.length + level = (children G vs z).entered.length ↔
    z.closed.length + level = z.entered.length := by
  obtain ⟨xs,ok⟩ := children_trace G vs z (fun u _ ↦ visit_trace G u)
  rw [ok.closed,ok.first.length_eq,List.length_append,List.length_append,List.length_reverse]
  omega

def Safe (G : Graph V) (v : V) :=
  ∀ z : Cursor V, ∀ level capacity : ℕ,
    z.closed.length + level = z.entered.length →
    (visit G ⟨v⟩ z).entered.length ≤ capacity →
    Fits G capacity level [v] z

theorem many (vs : List V) (balance : z.closed.length + level = z.entered.length)
    (room : (children G vs z).entered.length ≤ capacity)
    (ready : ∀ u ∈ vs, Safe G u) : Fits G capacity level vs z := by
  induction vs generalizing z with
  | nil => exact .empty z _ balance room
  | cons v vs ih =>
    let t := visit G ⟨v⟩ z
    have after : t.closed.length + level = t.entered.length :=
      ((traced G [v] z).mpr balance).2
    obtain ⟨le,_⟩ := (traced G vs t).mpr after
    have old := ready v List.mem_cons_self z level capacity balance (le.trans room)
    cases old with
    | check balanced size stack rec _ =>
      exact .check balanced size stack rec
        (ih after room (fun u h ↦ ready u (List.mem_cons_of_mem _ h)))

theorem safe (G : Graph V) (v : V) : Safe G v := by
  induction v using G.wf.induction with
  | h v ih =>
    intro z ℓ cap balance room
    obtain ⟨le,after⟩ := (traced G [v] z).mpr balance
    have bound := le.trans room
    refine .check balance bound (by omega) ?_ (.empty _ ℓ after room)
    intro call
    rw [visit_eq,call,ite_eq_right Bool.false_ne_true] at room
    exact many _ (by simp only [enter,List.length_cons]; omega) room ih

theorem stack (G : Graph V) (done : V → Bool) (root : V) :
    let z : Cursor V := ⟨done,0,[],[]⟩
    let cap := (visit G ⟨root⟩ z).entered.length
    Fits G cap 0 [root] z :=
  safe G root _ 0 _ rfl le_rfl

theorem pull_fits (D : Source V P) (direct : P → List V)
    (wf : WellFounded (fun u v ↦ u ∈ D.refs direct v)) (done : V → Bool) (root : V) :
    let result := pull D direct wf done root
    Fits ⟨D.refs direct,wf⟩ result.order.length 0 [root] ⟨done,0,[],[]⟩ := by
  dsimp only
  rw [← (pull_exact D direct wf done root).once.length_eq]
  simp only [pull,List.length_reverse]
  exact stack _ _ _

end BeeKEMVariants.Dynamic.Space.Stack
