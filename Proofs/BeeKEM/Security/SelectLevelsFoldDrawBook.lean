module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawOrder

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

namespace Sampling

variable {L w u : Nat} {B : Table m q} {I : Type}

variable [Fintype I] [Nonempty I] (T : I → Fin w → Table m q)

def count (m q L : Nat) := (L+1) * length m q

def dense (a : Demand m q) (L u : Nat) :=
  Fintype.card I ≤ L * (success T a u).card

theorem compress (L : Nat) :
    ∃ v : Fin (count m q L) → I, ∀ a : Demand m q, ∀ u : Nat, dense T a (L+1) u →
      ∃ j, v j ∈ success T a u := by
  classical
  let H := {a : Demand m q // ∃ u, dense T a (L+1) u}
  have small : Fintype.card H < 2^length m q :=
    (Fintype.card_le_of_injective (Subtype.val : H → Demand m q) Subtype.val_injective).trans_lt
      (few m q)
  let best : H → Nat := fun a ↦ Nat.find a.property
  have prob (a : H) : Fintype.card I ≤ (L+1) * (success T a.val (best a)).card :=
    Nat.find_spec a.property
  obtain ⟨v,all⟩ := Biased.hit_all (fun a : H ↦ success T a.val (best a)) prob (Nat.succ_pos L) small
  refine ⟨v,fun a u ok ↦ ?_⟩
  let r : H := ⟨a,u,ok⟩
  have le : best r ≤ u := Nat.find_min' r.property ok
  obtain ⟨j,yes⟩ := all r
  obtain ⟨x,hx⟩ := mem_success.mp yes
  exact ⟨j,mem_success.mpr ⟨x,hx.trans le⟩⟩

noncomputable def draws (L : Nat) := (compress T L).choose

noncomputable def book (L : Nat) (j : Fin (count m q L * w)) : Table m q :=
  T (draws T L (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

theorem covers (many : dense T (order k i t) (L+1) u) :
    ∃ j, (defects (book T L j) k i t).card ≤ u := by
  obtain ⟨a,yes⟩ := (compress T L).choose_spec _ _ many
  obtain ⟨r,low⟩ := mem_success.mp yes
  rw [errors_eq] at low
  exact ⟨finProdFinEquiv (a,r),by simpa only [book,draws,Equiv.symm_apply_apply] using low⟩

end Sampling

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
