module

public import Proofs.BeeKEM.Security.CommonPackCostKeyedDirectory
public import Proofs.BeeKEM.Security.CommonPackProfile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Route.Meter (Dispatch)
open Pack.Meter (UnitCode)

namespace Union

variable {P : Suite} {m q h B R p r : Nat}
    {D : Policy P m q h B} {E : Policy P m q h R}

def policy (D : Policy P m q h B) (E : Policy P m q h R) : Policy P m q h (B+R) where
  pos := D.pos.trans_le (Nat.le_add_right _ _)
  slice := D.slice
  causal := D.causal
  use := D.use
  initial i := Sum.elim D.initial E.initial (finSumFinEquiv.symm i)
  read i := Sum.elim D.read E.read (finSumFinEquiv.symm i)

def join (D : Policy.Family P m q h B) (E : Policy.Family P m q h R) :
    Policy.Family P m q h (B+R) := fun a ↦ policy (D a) (E a)

theorem left (D : Policy P m q h B) (E : Policy P m q h R) (T : Table P m q h)
    (i : Fin B) (t : Transcript (User m)) :
    ((policy D E).plan T).selected (finSumFinEquiv (.inl i)) t =
      (D.plan T).selected i t := by
  simp only [RowPlan.selected,Policy.plan,Online.planWith,Policy.online,policy,
    Equiv.symm_apply_apply,Sum.elim_inl]
  unfold Policy.first
  simp only [Equiv.symm_apply_apply,Sum.elim]

theorem right (D : Policy P m q h B) (E : Policy P m q h R) (T : Table P m q h)
    (i : Fin R) (t : Transcript (User m)) (slice : D.slice = E.slice) :
    ((policy D E).plan T).selected (finSumFinEquiv (.inr i)) t =
      (E.plan T).selected i t := by
  simp only [RowPlan.selected,Policy.plan,Online.planWith,Policy.online,policy,
    Equiv.symm_apply_apply,Sum.elim_inr,slice]
  unfold Policy.first
  simp only [Equiv.symm_apply_apply,Sum.elim]

theorem qualifies (D : Policy.Family P m q h B) (E : Policy.Family P m q h R)
    (x : Draw P m q h) (k : Nat) (t : Transcript (User m))
    (slice : (D (Derived.tags x)).slice = (E (Derived.tags x)).slice)
    (use : (D (Derived.tags x)).use = (E (Derived.tags x)).use) :
    (Policy.profile (join D E) x).Qualifies k t ↔
      (Policy.profile D x).Qualifies k t ∨ (Policy.profile E x).Qualifies k t := by
  let A := D (Derived.tags x)
  let F := E (Derived.tags x)
  let T := table x
  change (∃ i, ValidMask A.use k t (((policy A F).plan T).selected i t)) ↔
    (∃ i, ValidMask A.use k t ((A.plan T).selected i t)) ∨
    (∃ i, ValidMask F.use k t ((F.plan T).selected i t))
  have same : A.use = F.use := use
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl a => rw [left] at hi; exact .inl ⟨a,hi⟩
    | inr b => rw [right A F T b t slice,same] at hi; exact .inr ⟨b,hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨finSumFinEquiv (.inl i),by rw [left]; exact hi⟩
    · exact ⟨finSumFinEquiv (.inr i),by rw [right A F T i t slice,same]; exact hi⟩

variable (A : Routine D) (F : Routine E)

def run (i : Fin (B+R)) (a : Fin B → Tick Bool) (b : Fin R → Tick Bool) : Tick Bool :=
  let v := Sum.elim a b (finSumFinEquiv.symm i)
  ⟨v.value,v.steps+4⟩

theorem run_steps (i : Fin (B+R)) {a : Fin B → Tick Bool} {b : Fin R → Tick Bool}
    (ha : ∀ i, (a i).steps ≤ p) (hb : ∀ i, (b i).steps ≤ r) :
    (run i a b).steps ≤ p + r + 4 := by
  simp only [run]
  cases finSumFinEquiv.symm i with
  | inl j => exact Nat.add_le_add_right ((ha j).trans (Nat.le_add_right _ _)) _
  | inr j => exact Nat.add_le_add_right ((hb j).trans (Nat.le_add_left _ _)) _

def routine : Routine (policy D E) where
  slice := A.slice
  use := A.use
  initial i u keys := run i (fun j ↦ A.initial j u keys) (fun j ↦ F.initial j u keys)
  read i s keys prev xs :=
    run i (fun j ↦ A.read j s keys prev xs) (fun j ↦ F.read j s keys prev xs)
  initial_value i u keys := by
    simp only [run,policy]
    cases finSumFinEquiv.symm i with
    | inl j => exact A.initial_value j u keys
    | inr j => exact F.initial_value j u keys
  read_value i s keys prev xs := by
    simp only [run,policy]
    cases finSumFinEquiv.symm i with
    | inl j => exact A.read_value j s keys prev xs
    | inr j => exact F.read_value j s keys prev xs

theorem routine_within (leftCost : A.Within p) (rightCost : F.Within r) :
    (routine A F).Within (p+r+4) := by
  have le : p ≤ p+r+4 := by omega
  exact ⟨fun i xs len views ↦ (leftCost.slice i xs len views).trans le,
    fun a c ↦ (leftCost.use a c).trans le,
    fun i u keys ↦ run_steps i (fun j ↦ leftCost.initial j u keys)
      (fun j ↦ rightCost.initial j u keys),
    fun i s keys prev xs len views ↦ run_steps i
      (fun j ↦ leftCost.read j s keys prev xs len views)
      (fun j ↦ rightCost.read j s keys prev xs len views)⟩

def build {D : Policy.Family P m q h B} {E : Policy.Family P m q h R}
    (A : Builder D) (F : Builder E) : Builder (join D E) :=
  fun a ↦
    let l := A a
    let u := F a
    ⟨routine l.value u.value,l.steps+u.steps+4⟩

theorem build_within {D : Policy.Family P m q h B} {E : Policy.Family P m q h R}
    {A : Builder D} {F : Builder E} (leftCost : Builder.Within A p)
    (rightCost : Builder.Within F r) : Builder.Within (build A F) (p+r+4) :=
  fun a ↦ ⟨Nat.add_le_add_right (Nat.add_le_add (leftCost a).1 (rightCost a).1) 4,
    routine_within _ _ (leftCost a).2 (rightCost a).2⟩

end Union

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
