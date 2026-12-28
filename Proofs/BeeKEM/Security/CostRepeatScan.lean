module

public import Proofs.BeeKEM.Security.CostRepeatOpenProgram
public import Proofs.BeeKEM.Security.CostPoolController

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat

open Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {α β U : Type} {P : Suite} {N q : Nat}

theorem archive_length [DecidableEq U] (M : Network U P) (s : View) (k : Nat) (a : U) :
    (M.archive s a (.last k)).length ≤ s.card + 1 := by
  have le : (M.issued s a).card ≤ s.card + 1 :=
    (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1))
  apply (List.length_filterMap_le _ _).trans
  rw [Retention.keep, List.length_take, Finset.length_sort]
  exact (min_le_right _ _).trans le

theorem retained_length [DecidableEq U] (I : Public.Inputs U P) (s : Option (Public.Group U P))
    (k : Nat) (a : U) : (I.retained s k a).length ≤ Exposed.size s + 1 := by
  have small : ([I.initial a].take k).length ≤ Exposed.size s + 1 :=
    by rw [List.length_take]; exact (min_le_right _ 1).trans (Nat.le_add_left _ _)
  cases s with
  | none => exact small
  | some g =>
    rw [Public.Inputs.retained]
    simp only
    split
    · exact small
    · exact (archive_length g.net (g.inbox a) k a).trans
        (Nat.add_le_add_right (Finset.card_le_card (g.sub a)) 1)

section Lookup

variable [DecidableEq α]

def scanIndex (a : α) : List α → Tick Nat
  | [] => ⟨0, 1⟩
  | b :: xs =>
    if b = a then ⟨0, 2⟩
    else
      let t := scanIndex a xs
      ⟨t.value + 1, t.steps + 3⟩

theorem scanIndex_value (a : α) (xs : List α) : (scanIndex a xs).value = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases h : b = a
    · simp [scanIndex, h]
    · simp [scanIndex, h, List.idxOf_cons_ne _ h, ih]

theorem scanIndex_steps (a : α) (xs : List α) :
    (scanIndex a xs).steps ≤ 3 * xs.length + 1 := by
  induction xs with
  | nil => exact le_refl _
  | cons b xs ih =>
    rw [scanIndex, List.length_cons]
    split
    · exact (show 2 ≤ _ from by omega)
    · exact (Nat.add_le_add_right ih 3).trans (by omega)

def locateKey (pool : Fin N → α) (a : α) : Tick (Option (Fin N)) :=
  let xs := Path.gather fun i ↦ (⟨pool i, 1⟩ : Tick α)
  let idx := scanIndex a xs.value
  ⟨if h : idx.value < N then some ⟨idx.value, h⟩ else none, xs.steps + idx.steps + 3⟩

theorem locateKey_value (pool : Fin N → α) (a : α) :
    (locateKey pool a).value =
      if h : a ∈ List.ofFn pool then some (Batch.Pool.first pool a h) else none := by
  simp only [locateKey, Path.gather_value, scanIndex_value]
  by_cases mem : a ∈ List.ofFn pool
  · have h : (List.ofFn pool).idxOf a < N := by simpa using List.idxOf_lt_length_of_mem mem
    rw [dite_eq_left mem, dite_eq_left h]
    rfl
  · simp [mem]

theorem locateKey_steps (pool : Fin N → α) (a : α) :
    (locateKey pool a).steps ≤ 7 * N + 5 := by
  have h := Path.gather_steps (f := fun i ↦ (⟨pool i, 1⟩ : Tick α)) (p := 1)
    (fun _ ↦ le_refl _)
  simp only [locateKey, Path.gather_value]
  have next := scanIndex_steps a (List.ofFn fun i ↦ pool i)
  rw [List.length_ofFn] at next
  omega

theorem locateKey_byKey (pool : Fin N → α) (a : α) (table : Fin N → β) (fallback : β) :
    ((locateKey pool a).value.map table).getD fallback =
      Batch.Pool.byKey pool table fallback a := by
  rw [locateKey_value, Batch.Pool.byKey]
  split <;> rfl

end Lookup

def release (side : Draw P q) (a : Bool) (ps : List P.PK) : Tick (List (P.PK × P.SK)) :=
  collect (fun p ↦
    let j := locateKey (key side a) p
    let value := (j.value.map (fun i ↦ ((book side a).1 i).2)).getD ((book side a).1 0).2
    ⟨some (p, value), j.steps + 4⟩) ps

theorem release_value (side : Draw P q) (a : Bool) (ps : List P.PK) :
    (release side a ps).value = ps.map fun p ↦ (p, Repeated.lookup side a p) := by
  rw [release, collect_value]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro p _
  simp only [locateKey_byKey, Repeated.lookup]

def releaseBound (q : Nat) := scanBound (q+2) (7 * (q+2) + 5 + 4)

theorem release_steps (side : Draw P q) (a : Bool) {ps : List P.PK} (h : ps.length ≤ q+2) :
    (release side a ps).steps ≤ releaseBound q :=
  collect_steps h (fun p _ ↦ Nat.add_le_add_right (locateKey_steps (key side a) p) 4)

theorem compromise (u : Bool) (i : Slot q) (side : Draw P q) (vs : Fin 2 → Version P)
    {s : Option (Public.Group Bool P)} (seen : Exposed.size s ≤ q+1) (k : Nat) (a : Bool) :
    let I := exposed u i side vs
    let ps := I.retained s k a
    (release side a ps).value = I.compromise a ps ∧
      (release side a ps).steps ≤ releaseBound q := by
  refine ⟨release_value side a _, release_steps side a ?_⟩
  exact (retained_length _ s k a).trans (Nat.succ_le_succ seen)

theorem release_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ releaseBound (q z)) :=
  let m := hq.add (PolyBound.const 2)
  scan_poly m ((((PolyBound.const 7).mul m).add (PolyBound.const 5)).add (PolyBound.const 4))

end Proofs.BeeKEM.Security.Cost.Repeat
