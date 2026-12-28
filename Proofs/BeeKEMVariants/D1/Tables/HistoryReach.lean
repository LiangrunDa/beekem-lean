module

public import Proofs.BeeKEMVariants.D1.Tables.HistorySource

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

inductive Reach (G : Graph V) (old : V → Bool) (root : V) : V → Prop where
  | start (new : old root = false) : Reach G old root root
  | next {v u : V} (fromV : Reach G old root v) (edge : u ∈ G.refs v)
      (new : old u = false) : Reach G old root u

variable [DecidableEq V] {P : Type} {D : Source V P} {G : Graph V} {root v : V}
    {old s t : V → Bool} {xs : List V} {z : Result V}

theorem Adds.dependencies (steps : Adds G s xs t) {u : V} (mem : v ∈ xs)
    (edge : u ∈ G.refs v) : t u = true := by
  induction steps with
  | nil => contradiction
  | cons _ ready rest ih =>
    rcases List.mem_cons.mp mem with rfl | late
    · exact rest.old ((marked_iff ..).mpr (.inl (ready u edge)))
    exact ih late

theorem Adds.reached (steps : Adds G s xs t)
    (new : ∀ u ∈ xs, old u = false)
    (src : ∀ u ∈ xs, u = root ∨ ∃ p ∈ xs, u ∈ G.refs p) :
    ∀ u ∈ xs, Reach G old root u := by
  induction steps with
  | nil => simp
  | @cons s t v xs fresh ready rest ih =>
    have tail : ∀ u ∈ xs, u = root ∨ ∃ p ∈ xs, u ∈ G.refs p := by
      intro u hu
      rcases src u (List.mem_cons_of_mem _ hu) with rfl | ⟨p,hp,edge⟩
      · exact .inl rfl
      rcases List.mem_cons.mp hp with rfl | later
      · have done := (marked_iff _ p _).mpr (Or.inl (ready _ edge))
        exact (Bool.noConfusion ((rest.fresh hu).symm.trans done))
      exact .inr ⟨p,later,edge⟩
    have path := ih (fun u h ↦ new u (List.mem_cons_of_mem _ h)) tail
    intro u h
    rcases List.mem_cons.mp h with rfl | later
    · have empty := new _ List.mem_cons_self
      rcases src _ List.mem_cons_self with rfl | ⟨p,hp,edge⟩
      · exact .start empty
      rcases List.mem_cons.mp hp with rfl | late
      · exact Bool.noConfusion (fresh.symm.trans (ready _ edge))
      exact .next (path p late) edge empty
    exact path u later

theorem Exact.reach (h : Exact D G old root z) (u : V) :
    u ∈ z.order ↔ Reach G old root u := by
  refine ⟨h.schedule.reached (fun _ mem ↦ h.schedule.fresh mem) h.origin u,?_⟩
  intro path
  induction path with
  | start new => exact ((h.schedule.done _).mp h.obtained).resolve_left (by simp [new])
  | next _ edge new ih =>
    exact ((h.schedule.done _).mp (h.schedule.dependencies ih edge)).resolve_left (by simp [new])

theorem Exact.no_read (h : Exact D G old root z) (hit : old root = true) :
    z.order = [] ∧ z.first = [] ∧ z.transfer = [] ∧ z.reserve = [] ∧ z.probes = 1 := by
  have miss : ∀ v, Reach G old root v → False := by
    intro u path
    induction path with
    | start new => simp [hit] at new
    | next _ _ _ ih => exact ih
  have nil : z.order = [] := List.eq_nil_iff_forall_not_mem.mpr fun u hu ↦ miss u ((h.reach u).mp hu)
  have fst : z.first = [] := List.eq_nil_of_length_eq_zero (by rw [h.once.length_eq,nil]; rfl)
  simp [nil,fst,h.transfer,h.reserved,h.probes,edges]

end BeeKEMVariants.Dynamic.HistoryPull
