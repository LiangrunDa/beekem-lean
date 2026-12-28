module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsPivot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Separator (Order orders fee)

variable {A B : Separator.Row m} {x y : User m} {p : Order m}

def liftRows (A : Separator.Row m) : Separator.Row (m+1) := A.map Fin.castSuccEmb

def marker (m : Nat) : User (m+1) := Fin.last (m+1)

theorem mem_lift {u : User (m+1)} :
    u ∈ liftRows A ↔ ∃ x ∈ A, x.castSucc = u := by
  rw [liftRows,mem_map]
  rfl

theorem marker_out : marker m ∉ liftRows A := by
  intro bad
  obtain ⟨a,_,eq⟩ := mem_lift.mp bad
  exact Fin.castSucc_ne_last a eq

theorem lift_free (free : Disjoint A B) :
    Disjoint (liftRows A) (insert (marker m) (liftRows B)) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain rfl|mem := mem_insert.mp hv
  · exact marker_out hu
  obtain ⟨a,ha,rfl⟩ := mem_lift.mp hu
  obtain ⟨b,hb,eq⟩ := mem_lift.mp mem
  exact disjoint_left.mp free ha ((Fin.castSucc_injective _ eq) ▸ hb)

def cut (p : Order (m+1)) : Separator.Row m :=
  univ.filter fun x ↦ p x.castSucc < p (marker m)

def cuts (A B : Separator.Row m) : Finset (Order (m+1)) :=
  univ.filter fun p ↦ A ⊆ cut p ∧ Disjoint (cut p) B

theorem mem_cuts {u : Order (m+1)} :
    u ∈ cuts A B ↔ A ⊆ cut u ∧ Disjoint (cut u) B := by simp [cuts]

theorem cuts_eq (A B : Separator.Row m) :
    cuts A B = pivots (liftRows A) (insert (marker m) (liftRows B)) (marker m) := by
  ext u
  rw [mem_cuts,mem_pivots]
  constructor
  · rintro ⟨lo,hi⟩
    constructor
    · intro a mem
      obtain ⟨x,hx,rfl⟩ := mem_lift.mp mem
      exact (mem_filter.mp (lo hx)).2
    intro b mem
    rcases mem_insert.mp mem with rfl|hb
    · exact le_rfl
    obtain ⟨x,hx,rfl⟩ := mem_lift.mp hb
    exact le_of_not_gt fun lt ↦ disjoint_left.mp hi (mem_filter.mpr ⟨mem_univ _,lt⟩) hx
  rintro ⟨lo,hi⟩
  exact ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ _,lo _ (mem_lift.mpr ⟨x,hx,rfl⟩)⟩,
    disjoint_left.mpr fun x hc hb ↦ (mem_filter.mp hc).2.not_ge
      (hi _ (mem_insert_of_mem (mem_lift.mpr ⟨x,hb,rfl⟩)))⟩

theorem factor (a b : Nat) :
    (a+b+1).choose a * (b+1) = (a+b+1) * (a+b).choose a := by
  rw [show a+b+1 = a+(b+1) by omega,Nat.choose_symm_add,
    ← Nat.add_assoc,← Nat.add_one_mul_choose_eq (a+b) b,show (a+b).choose a = (a+b).choose b from Nat.choose_symm_add]

theorem cuts_count (free : Disjoint A B) :
    (A.card+B.card+1) * fee A B * (cuts A B).card = Fintype.card (Order (m+1)) := by
  have eq := pivot_count (lift_free free) (mem_insert_self _ _)
  rw [← cuts_eq,fee,card_insert_of_notMem marker_out,liftRows,liftRows,card_map,card_map,
    ← Nat.add_assoc,← Nat.mul_assoc,factor] at eq
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
