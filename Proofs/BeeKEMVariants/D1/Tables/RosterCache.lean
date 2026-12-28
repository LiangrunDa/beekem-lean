module

public import Proofs.BeeKEMVariants.D1.Tables.RosterDelivery

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

variable {t : View} {is : List Nat} {e : Variants.C1.Event (Fin M)}
  {state : Ledger.State (Fin M)} {r : Request (Fin M)}

def own (x : Fin M) (z : Range.Index × Nat) (a : Item M) : Range.Index × Nat :=
  (advance z.1 a,shift z.1 a x z.2)

theorem Chain.own_eq (chain : Chain g s is t) (rep : Range.Index.Represents g.dag g.event s idx)
    (x : Fin M) :
    let as := packets g is
    as.foldl (own x) (idx,tau g.dag g.event s x) =
      (as.foldl advance idx,tau g.dag g.event t x) := by
  induction chain generalizing idx with
  | done => rfl
  | next _ hc _ hi ready _ ih =>
    simp only [packets,List.map_cons,List.foldl_cons,own,shift_value rep hc hi ready]
    exact ih (rep.step hc hi ready)

theorem delivery_own
    (rep : Range.Index.Represents state.hist.dag state.hist.event (state.hist.inbox x) idx)
    (hit : Ledger.plan state r = .receive x i) :
    let g := state.hist
    let h := (Ledger.step state r).hist
    let as := packets g (additional g x i)
    as.foldl (own x) (idx,tau g.dag g.event (g.inbox x) x) =
      (as.foldl advance idx,tau h.dag h.event (h.inbox x) x) := by
  obtain ⟨_,_,known,_,eq,_⟩ := Ledger.receive_origin hit
  rw [eq]
  exact (receive_chain x known).own_eq rep x

theorem local_data (rep : Range.Index.Represents g.dag g.event (g.inbox e.author) idx) :
    localItem g e = ⟨e,g.rank,idx.n,drops g (g.inbox e.author) e.author,
      tau g.dag g.event (g.inbox e.author) e.author⟩ := by rw [rep.count]; rfl

theorem initial (g : Variants.C1.History (Fin M)) (x : Fin M) :
    rows g ∅ = [] ∧ binding g ∅ = (fun _ ↦ none) ∧ drops g ∅ = (fun _ ↦ 0) ∧
      last g ∅ = (fun _ ↦ 0) ∧ tau g.dag g.event ∅ x = 0 ∧
      Range.Index.Represents g.dag g.event ∅ Range.Index.empty := by
  have nil : rows g ∅ = [] := List.eq_nil_of_length_eq_zero (by
    rw [length_rows]
    simp [Roster.roster])
  refine ⟨nil,?_,?_,?_,tau_zero.mpr (by simp [removals]),Range.Index.represents_empty _ _⟩
  · funext y
    rw [binding_none]
    intro act
    have mem : key (tau g.dag g.event ∅ y) y ∈ rows g ∅ :=
      (rows_mem _).mpr ⟨act,rfl⟩
    rw [nil] at mem
    contradiction
  · funext y
    simp [drops,removals]
  · funext y
    simp [last,latest,Variants.C1.rows]

theorem unchanged (rep : Range.Index.Represents g.dag g.event (g.inbox x) idx)
    (ext : g.Extends h) (eq : h.inbox x = g.inbox x) :
    rows h (h.inbox x) = rows g (g.inbox x) ∧
      binding h (h.inbox x) = binding g (g.inbox x) ∧
      drops h (h.inbox x) = drops g (g.inbox x) ∧
      last h (h.inbox x) = last g (g.inbox x) ∧
      tau h.dag h.event (h.inbox x) x = tau g.dag g.event (g.inbox x) x ∧
      Range.Index.Represents h.dag h.event (h.inbox x) idx := by
  rw [eq]
  have sub := g.sub x
  exact ⟨rows_stable ext sub,binding_stable ext sub,drops_stable ext sub,last_stable ext sub,
    tau_stable ext sub,rep.stable ext sub⟩

end BeeKEMVariants.Dynamic.HotRoster
