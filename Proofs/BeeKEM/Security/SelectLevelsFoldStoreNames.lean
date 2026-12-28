module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreTransfer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

def payers (k : Nat) (i : Slot q) (t : Transcript (User m)) : Finset (User m) :=
  univ.filter fun x ↦ ∃ j, due k i t x j = true

theorem payer_iff : x ∈ payers k i t ↔ ∃ j, due k i t x j = true := by
  rw [payers,mem_filter,and_iff_right (mem_univ _)]

theorem exposed : payers k i t ⊆ LeafChoice.exposed t := by
  intro x yes
  obtain ⟨j,read⟩ := payer_iff.mp yes
  obtain ⟨_,s,leak,_⟩ := due_iff.mp read
  exact LeafChoice.mem_exposed.mpr ⟨s,leak⟩

abbrev Note (m q R : Nat) := Fin R → User m × Fin (q+2)

def policy (w : Note m q R) : Table m q :=
  fun x j ↦ decide (∀ a, (w a).1 = x → (w a).2.val = j.val+1)

theorem need_names {w : Note m q R} (ok : Matches (policy w) k i t) :
    payers k i t ⊆ univ.image (fun a ↦ (w a).1) := by
  intro x mem
  obtain ⟨j,yes⟩ := payer_iff.mp mem
  by_contra absent
  have held : policy w x j = true := decide_eq_true fun a eq ↦
    (absent (mem_image.mpr ⟨a,mem_univ _,eq⟩)).elim
  exact Bool.noConfusion (held.symm.trans (ok.2 x j yes))

theorem pack_iff (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    (∃ w : Note m q R, Matches (policy w) k i t) ↔ (payers k i t).card ≤ R := by
  constructor
  · rintro ⟨w,ok⟩
    exact (card_le_card (need_names ok)).trans
      (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
  intro le
  let g := fun x ↦ (x,Reserve.plan i t x)
  obtain ⟨w,labels,each⟩ := RunBook.pack (payers k i t) g (g 0) le
  refine ⟨w,fun x j eq ↦ decide_eq_true ?_,fun x j debt ↦ Bool.eq_false_iff.mpr ?_⟩
  · intro r name
    have valid : ∃ y, w r = g y := by
      rcases labels r with blank|⟨y,_,label⟩
      · exact ⟨0,blank⟩
      exact ⟨y,label⟩
    obtain ⟨y,label⟩ := valid
    rw [label] at name ⊢
    change y = x at name
    subst y
    exact eq
  intro held
  obtain ⟨r,label⟩ := each x (payer_iff.mpr ⟨j,debt⟩)
  have yes := of_decide_eq_true held r
  rw [label] at yes
  exact due_not_last log hit debt (yes rfl)

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
