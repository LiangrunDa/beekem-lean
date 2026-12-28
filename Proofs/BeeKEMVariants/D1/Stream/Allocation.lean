module

public import Proofs.BeeKEMVariants.D1.Transport.FanBill

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} [LinearOrder U] (fee : Note U Sig → ℕ) (sign : Sign U Sig)
    (y : U) (s : Ledger.State U) (q : State U Sig)

theorem advance_cost (r : Request U) :
    cost fee q.files ≤ cost fee (Trace.advance sign y s r q).files := by
  simp only [Trace.advance]
  cases Trace.touch s r y with
  | none => exact le_rfl
  | some i =>
    dsimp only [State.next,State.compact]
    split
    · exact le_rfl
    · simp [cost,State.prepare]

theorem drive_cost (rs : List (Request U)) :
    cost fee q.files ≤ cost fee (Trace.drive sign y s q rs).files := by
  induction rs generalizing s q with
  | nil => exact le_rfl
  | cons x xs step =>
    exact (advance_cost fee sign y s q x).trans (step _ _)

theorem allocate (rs : List (Request U)) (indices : Finset ℕ)
    (sub : (Ledger.run s rs).hist.seen ⊆ indices) :
    ∑ i ∈ indices, bill fee sign y i s q rs =
      cost fee (Trace.drive sign y s q rs).files - cost fee q.files := by
  induction rs generalizing s q with
  | nil => simp [bill,Trace.drive]
  | cons r rs ih =>
    have head : ∑ i ∈ indices, charge fee sign y i s q r =
        cost fee (Trace.advance sign y s r q).files - cost fee q.files := by
      unfold charge
      cases hit : Trace.touch s r y with
      | none => simp [Trace.advance,hit]
      | some j =>
        have mem := sub ((Ledger.run_extends (Ledger.step s r) rs).seen (Trace.touched hit).1)
        simp [mem]
    have tail := ih (Ledger.step s r) (Trace.advance sign y s r q) sub
    have pos := advance_cost fee sign y s q r
    simp only [Trace.drive,bill,Finset.sum_add_distrib,head] at tail ⊢
    rw [tail]
    have ge := drive_cost fee sign y (Ledger.step s r) (Trace.advance sign y s r q) rs
    omega

theorem total_cost [Fintype U] (anchor : U) (rs : List (Request U)) (indices : Finset ℕ)
    (sub : (Ledger.run (Ledger.init anchor) rs).hist.seen ⊆ indices) :
    ∑ i ∈ indices, total fee sign anchor i rs =
      ∑ u, cost fee (Trace.endpoint sign u anchor rs).files := by
  unfold total
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [allocate fee sign u (Ledger.init anchor) State.empty rs indices sub]
  exact Nat.sub_zero _

end Proofs.BeeKEM.Variants.C1.Head.Fan
