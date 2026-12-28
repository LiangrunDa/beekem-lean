module

public import Proofs.BeeKEM.Security.CostBase

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost

variable {U : Type} {qs : List (Query U)} {g : DAG} {x : U} {κ q : Nat}

theorem chain_length {f : Fin κ → Nat} (ch : UpdateChain g qs x f) : κ ≤ qs.length := by
  have sub : Finset.univ.image f ⊆ (Game.updateIds qs).toFinset := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.update x (f a), ch.present a, rfl⟩)
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ ch.strictMono.injective, Finset.card_univ,
    Fintype.card_fin] at h
  exact h.trans (List.length_filterMap_le _ _)

def Reaches (g : DAG) (qs : List (Query U)) (x : U) (b : Nat → Tick Bool) (d i : Nat) : Prop :=
  ∃ f : Fin (d + 1) → Nat, UpdateChain g qs x f ∧
    (b (f 0)).value = true ∧ f (Fin.last d) = i

theorem reaches_zero (b : Nat → Tick Bool) (i : Nat) :
    Reaches g qs x b 0 i ↔ Query.update x i ∈ qs ∧ (b i).value = true := by
  constructor
  · rintro ⟨f, ch, hb, rfl⟩
    exact ⟨ch.present _, hb⟩
  · rintro ⟨hi, hb⟩
    exact ⟨fun _ ↦ i, ⟨fun _ ↦ hi, fun {_ _} lt ↦ by omega⟩, hb, rfl⟩

theorem reaches_succ (b : Nat → Tick Bool) (d i : Nat) :
    Reaches g qs x b (d + 1) i ↔
      Query.update x i ∈ qs ∧ ∃ j, Reaches g qs x b d j ∧ j ∈ g.past i := by
  constructor
  · rintro ⟨f, ch, hb, rfl⟩
    exact ⟨ch.present _, f (Fin.last d).castSucc,
      ⟨_, ch.restrict (Nat.le_succ (d + 1)), hb, rfl⟩, ch.ordered (Fin.castSucc_lt_last _)⟩
  · rintro ⟨hi, _, ⟨f, ch, hb, rfl⟩, edge⟩
    let e := Fin.lastCases (motive := fun _ ↦ Nat) i f
    refine ⟨e, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro a
      induction a using Fin.lastCases with
      | last => simpa [e] using hi
      | cast a => simpa [e] using ch.present a
    · intro a j lt
      induction a using Fin.lastCases with
      | last => exact False.elim ((Fin.le_last j).not_gt lt)
      | cast a =>
        induction j using Fin.lastCases with
        | last =>
          simp only [e, Fin.lastCases_castSucc, Fin.lastCases_last]
          rcases (Fin.le_last a).eq_or_lt with eq | h
          · exact eq.symm ▸ edge
          · exact g.trans edge (ch.ordered h)
        | cast j =>
          simp only [e, Fin.lastCases_castSucc]
          exact ch.ordered lt
    · change (b (e (Fin.castSucc 0))).value = true
      simpa only [e, Fin.lastCases_castSucc] using hb
    · simp [e]

variable [DecidableEq U]

def selectUpdate (x : U) (b : Nat → Tick Bool) : Query U → Tick (Option Nat)
  | .update y i =>
    if x = y then
      let t := b i
      ⟨if t.value then some i else none, t.steps + 3⟩
    else ⟨none, 2⟩
  | _ => ⟨none, 1⟩

def select (qs : List (Query U)) (x : U) (b : Nat → Tick Bool) :=
  collect (selectUpdate x b) qs

@[simp] theorem select_mem (b : Nat → Tick Bool) (i : Nat) :
    i ∈ (select qs x b).value ↔ Query.update x i ∈ qs ∧ (b i).value = true := by
  rw [select, collect_mem]
  constructor
  · rintro ⟨a, ha, hh⟩
    cases a <;> simp [selectUpdate] at hh
    split at hh
    · rename_i h
      subst h
      split at hh
      · cases hh
        exact ⟨ha, by assumption⟩
      · contradiction
    · contradiction
  · rintro ⟨hu, hb⟩
    exact ⟨.update x i, hu, by simp [selectUpdate, hb]⟩

theorem select_steps {p : Nat} {b : Nat → Tick Bool}
    (len : qs.length ≤ q) (each : ∀ i, (b i).steps ≤ p) :
    (select qs x b).steps ≤ scanBound q (p + 3) := by
  apply collect_steps len
  intro a _
  cases a <;> simp [selectUpdate]
  split <;> simp [each]

def before (g : DAG) (i j : Nat) : Tick Bool := ⟨decide (i ∈ g.past j), 1⟩

def beforeOrAt (g : DAG) (i j : Nat) : Tick Bool :=
  ⟨decide (i = j ∨ i ∈ g.past j), 3⟩

@[simp] theorem before_true (g : DAG) (i j : Nat) :
    (before g i j).value = true ↔ i ∈ g.past j := by simp [before]

@[simp] theorem beforeOrAt_true (g : DAG) (i j : Nat) :
    (beforeOrAt g i j).value = true ↔ i ∈ g.atEvent j := by
  simp [beforeOrAt, DAG.atEvent]

def ends (g : DAG) (qs : List (Query U)) (x : U) (b : Nat → Tick Bool) :
    Nat → Tick (List Nat)
  | 0 => select qs x b
  | d + 1 =>
    let prev := ends g qs x b d
    let next := select qs x (fun i ↦ someOf prev.value (fun j ↦ before g j i))
    ⟨next.value, prev.steps + next.steps + 1⟩

theorem ends_length (b : Nat → Tick Bool) (d : Nat) :
    (ends g qs x b d).value.length ≤ qs.length := by
  cases d <;> simp only [ends, select] <;> exact collect_length _ _

@[simp] theorem ends_mem (b : Nat → Tick Bool) (d i : Nat) :
    i ∈ (ends g qs x b d).value ↔ Reaches g qs x b d i := by
  induction d generalizing i with
  | zero => simp [ends, reaches_zero]
  | succ d ih => simp [ends, reaches_succ, ih]

def roundBound (q : Nat) := scanBound q (scanBound q 1 + 5 + 3) + 1

theorem ends_steps {b : Nat → Tick Bool} (d : Nat)
    (len : qs.length ≤ q) (each : ∀ i, (b i).steps ≤ 5) :
    (ends g qs x b d).steps ≤ (d + 1) * roundBound q := by
  induction d with
  | zero =>
    rw [ends, Nat.zero_add, one_mul, roundBound]
    exact (select_steps len each).trans
      ((scan_mono le_rfl (by omega)).trans (Nat.le_succ _))
  | succ d ih =>
    have next : (select qs x (fun i ↦ someOf (ends g qs x b d).value
        (fun j ↦ before g j i))).steps ≤ scanBound q (scanBound q 1 + 5 + 3) := by
      apply select_steps len
      intro i
      exact (someOf_steps ((ends_length _ _).trans len)
        (fun _ _ ↦ show (before _ _ _).steps ≤ 1 from le_rfl)).trans (by omega)
    rw [ends, Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add ih next) 1).trans_eq (Nat.add_assoc _ _ _)

def chain (g : DAG) (qs : List (Query U)) (x : U) (o : Nat)
    (b : Nat → Tick Bool) : Nat → Tick Bool
  | 0 => ⟨false, 1⟩
  | d + 1 =>
    if d + 1 ≤ qs.length then
      let last := ends g qs x b d
      let final := someOf last.value (fun i ↦ beforeOrAt g i o)
      ⟨final.value, qs.length + 3 + last.steps + final.steps⟩
    else ⟨false, qs.length + 3⟩

theorem chain_true (b : Nat → Tick Bool) (o : Nat) :
    (chain g qs x o b κ).value = true ↔
    ∃ (pos : 0 < κ) (f : Fin κ → Nat), UpdateChain g qs x f ∧
      (b (f ⟨0, pos⟩)).value = true ∧ f ⟨κ - 1, by omega⟩ ∈ g.atEvent o := by
  cases κ with
  | zero => simp [chain]
  | succ d =>
    rw [chain]
    split
    · simp only [someOf_true, ends_mem, beforeOrAt_true]
      constructor
      · rintro ⟨_, ⟨f, ch, hb, rfl⟩, h⟩
        exact ⟨Nat.succ_pos _, f, ch, hb, h⟩
      · rintro ⟨_, f, ch, hb, h⟩
        exact ⟨f (Fin.last d), ⟨f, ch, hb, rfl⟩, h⟩
    · rename_i tooLong
      constructor
      · intro h
        contradiction
      · rintro ⟨_, _, ch, _⟩
        exact False.elim (tooLong (chain_length ch))

def chainBound (q : Nat) := q + 3 + q * roundBound q + scanBound q 3

theorem chain_steps {b : Nat → Tick Bool} (o : Nat)
    (len : qs.length ≤ q) (each : ∀ i, (b i).steps ≤ 5) :
    (chain g qs x o b κ).steps ≤ chainBound q := by
  unfold chainBound
  cases κ with
  | zero => simp only [chain]; omega
  | succ d =>
    rw [chain]
    split
    · rename_i le
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right len _)
        ((ends_steps d len each).trans (Nat.mul_le_mul_right _ (le.trans len))))
        (someOf_steps ((ends_length _ _).trans len) (fun _ _ ↦ le_rfl))
    · exact (Nat.add_le_add_right len _).trans (by omega)

theorem chain_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ chainBound (q z)) :=
  let round := (scan_poly hq (((scan_poly hq (PolyBound.const 1)).add
    (PolyBound.const 5)).add (PolyBound.const 3))).add (PolyBound.const 1)
  ((hq.add (PolyBound.const 3)).add (hq.mul round)).add (scan_poly hq (PolyBound.const 3))

end Proofs.BeeKEM.Security.Cost
