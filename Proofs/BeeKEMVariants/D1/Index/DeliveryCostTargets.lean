module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostRate

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery.Accounting

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Head

variable {M i c : ℕ} {y : Fin M} {s : Ledger.State (Fin M)} {d : Head.State (Fin M) Unit}

def excess (p : Head.Note (Fin M) Unit) := p.body.length - 4

def allowance (h : History (Fin M)) (i : ℕ) (y : Fin M) :=
  if Fan.directed (h.event i) = some y then (h.dag.past i).card else 0

theorem updates_form (tracked : Head.Trace.Tracked (Meta.token M) y s d c)
    (r : Request (Fin M)) :
    updates y i s d r = [] ∨
      ∃ p, updates y i s d r = [p] ∧ y ∈ Fan.once s i r ∧
        excess p ≤ allowance (Ledger.step s r).hist i y := by
  by_cases hit : Head.Trace.touch s r y = some i
  · have mem := Fan.once_iff.mpr hit
    rw [updates,ite_eq_left hit]
    unfold Head.Trace.touch at hit
    cases sent : Ledger.plan s r with
    | publish e =>
      left
      rw [(Head.Trace.published sent (Meta.token M) y d).1]
      simp [delta]
    | receive u j =>
      simp [sent] at hit
      obtain ⟨rfl,rfl⟩ := hit
      rcases tracked.received sent with same | ⟨body,_,len,added⟩
      · left
        rw [same]
        simp [delta]
      right
      refine ⟨Head.signBody (Meta.token M) y d.files body,?_,mem,?_⟩
      · rw [added]
        simp [delta]
      change body.length - 4 ≤ _
      have old := (Ledger.receive_origin sent).2.2.1
      have ext := Ledger.step_extends s r
      rw [allowance,ext.event _ old,ext.past _ old]
      refine (Nat.sub_le_iff_le_add.mpr len).trans ?_
      split
      · exact Finset.card_le_card Finset.sdiff_subset
      rename_i no
      have main := (Fan.exception sent).resolve_right no
      simp only [Fan.ordinary,Bool.and_eq_true,decide_eq_true_eq] at main
      exact (debt_zero main.2).le
    | _ => simp [sent] at hit
  exact .inl (ite_eq_right hit)

theorem triggered_none {rs : List (Request (Fin M))} (no : y ∉ Fan.sites s i rs)
    (d : Head.State (Fin M) Unit) : triggered y i s d rs = [] := by
  induction rs generalizing s d with
  | nil => rfl
  | cons r rs ih =>
    rw [Fan.sites,List.mem_append] at no
    have miss := mt Fan.once_iff.mpr (fun h ↦ no (.inl h))
    rw [triggered,updates,ite_eq_right miss,ih (fun h ↦ no (.inr h))]
    rfl

theorem triggered_form (tracked : Head.Trace.Tracked (Meta.token M) y s d c)
    (rs : List (Request (Fin M))) :
    triggered y i s d rs = [] ∨
      ∃ p, triggered y i s d rs = [p] ∧ y ∈ Fan.sites s i rs ∧
        excess p ≤ allowance (Ledger.run s rs).hist i y := by
  induction rs generalizing s d c with
  | nil => exact .inl rfl
  | cons r rs ih =>
    rw [triggered,Fan.sites,Ledger.run_cons]
    rcases updates_form (i := i) tracked r with same | ⟨p,added,mem,small⟩
    · rw [same,List.nil_append]
      rcases ih (tracked.step r) with none | ⟨v,eq,hit,bound⟩
      · exact .inl none
      exact .inr ⟨v,eq,List.mem_append_right _ hit,bound⟩
    have no : y ∉ Fan.sites (Ledger.step s r) i rs :=
      fun h ↦ (Fan.sites_new h).1 (Fan.once_new mem).2
    rw [added,triggered_none no,List.append_nil]
    have known := (Head.Trace.touched (Fan.once_iff.mp mem)).1
    have ext := Ledger.run_extends (Ledger.step s r) rs
    refine .inr ⟨p,rfl,List.mem_append_left _ mem,?_⟩
    rw [allowance,ext.event i known,ext.past i known]
    exact small

end BeeKEMVariants.Dynamic.Delivery.Accounting
