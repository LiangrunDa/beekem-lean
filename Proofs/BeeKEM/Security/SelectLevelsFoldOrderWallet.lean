module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderLedger

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

open Finset
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (author author_of author_same)
open TracePlan (required)

variable {p : Rule (User m)} {t : Transcript (User m)} {M : Mask m q}
    {hh : 0 < h} {b : User m} {i j : Slot q} {e : Nat}

def Permitted (p : Rule (User m)) (M : Mask m q) (t : Transcript (User m)) :=
  (∀ b, M.initial b ≠ true) ∧
    ∀ j, M.row j = true → ∀ b, Query.update b (j.val+1) ∈ t.log → p b (j.val+1) = true

theorem last_has_zero (t : Transcript (User m)) (b : User m) (e : Nat) :
    Scan.issuedAfter t.log (t.dag.atEvent e) b e = 0 := by
  rw [Scan.issuedAfter,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro r mem
  obtain ⟨old,lt⟩ := mem_filter.mp mem
  exact lt.not_ge (Cone.le_event (Scan.mem_personalEvents.mp old).1)

theorem Ledger.wallet (ok : Ledger p (Reserve.ids m) t) :
    M.OutsideWallet t.log 1 ↔ Permitted p M t := by
  constructor
  · intro safe
    constructor
    · intro x on
      have late := (safe x ∅ (ok.registered x (Reserve.ids_mem x))).1 on
      simp [Scan.later] at late
    intro j on x rot
    by_contra no
    have leak := ok.all _ _ rot (Nat.succ_pos _) (Bool.eq_false_iff.mpr no)
    have late := (safe _ _ leak).2 j on (mem_insert_self ..) rot
    rw [last_has_zero] at late
    contradiction
  rintro ⟨init,rows⟩ x s leak
  refine ⟨fun on ↦ (init x on).elim,?_⟩
  intro j on seen rot
  rcases ok.only _ _ leak with rfl|⟨e,_,read,up,rfl⟩
  · exact (notMem_empty _ seen).elim
  have ne : j.val+1 ≠ e := by
    rintro rfl
    exact Bool.noConfusion ((rows j on x rot).symm.trans read)
  have early := t.dag.ranked ((mem_insert.mp seen).resolve_left ne)
  exact card_pos.mpr ⟨e,mem_filter.mpr
    ⟨Scan.mem_personalEvents.mpr ⟨mem_insert_self ..,.inr up⟩,early⟩⟩

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
