module

public import Proofs.BeeKEMVariants.D1.Index.Delivery
public import Proofs.BeeKEMVariants.D1.Stream.Exact
public import Proofs.BeeKEMVariants.D1.Stream.UpdateBill

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery.Accounting

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Head

variable {M : ℕ}

abbrev Notes (M : ℕ) := Head.Archive (Fin M) Unit

def delta (old new : Notes M) := new.take (new.length-old.length)

def updates (y : Fin M) (i : ℕ) (s : Ledger.State (Fin M))
    (d : Head.State (Fin M) Unit) (r : Request (Fin M)) : Notes M :=
  if Head.Trace.touch s r y = some i then
    delta d.files (Head.Trace.advance (Meta.token M) y s r d).files
  else []

def triggered (y : Fin M) (i : ℕ) (s : Ledger.State (Fin M))
    (d : Head.State (Fin M) Unit) : List (Request (Fin M)) → Notes M
  | [] => []
  | r :: rs => updates y i s d r ++
      triggered y i (Ledger.step s r) (Head.Trace.advance (Meta.token M) y s r d) rs

variable (f : Head.Note (Fin M) Unit → ℕ) (y : Fin M) (i : ℕ) (s : Ledger.State (Fin M))
    (d : Head.State (Fin M) Unit) (r : Request (Fin M)) (rs : List (Request (Fin M)))

theorem new_files :
    let a := (Head.Trace.advance (Meta.token M) y s r d).files
    delta d.files a ++ d.files = a := by
  dsimp only [Head.Trace.advance]
  cases Head.Trace.touch s r y with
  | none => simp [delta]
  | some j =>
    dsimp only [State.next,State.compact]
    split <;> simp [delta,State.prepare]

theorem delta_cost : Fan.cost f (updates y i s d r) =
    Fan.charge f (Meta.token M) y i s d r := by
  rw [updates,Fan.charge]
  split
  · have eq := congrArg (Fan.cost f) (new_files y s d r)
    simp only [Fan.cost,List.map_append,List.sum_append] at eq
    unfold Fan.cost
    omega
  rfl

theorem triggered_cost : Fan.cost f (triggered y i s d rs) =
    Fan.bill f (Meta.token M) y i s d rs := by
  induction rs generalizing s d with
  | nil => rfl
  | cons r rs ih =>
    rw [triggered,Fan.bill,← delta_cost,← ih]
    simp only [Fan.cost,List.map_append,List.sum_append]

theorem retained :
    d.files ⊆ (Head.Trace.drive (Meta.token M) y s d rs).files ∧
    triggered y i s d rs ⊆ (Head.Trace.drive (Meta.token M) y s d rs).files := by
  induction rs generalizing s d with
  | nil => exact ⟨List.Subset.refl _,List.nil_subset _⟩
  | cons r rs ih =>
    rw [triggered,Head.Trace.drive]
    let next := Head.Trace.advance (Meta.token M) y s r d
    obtain ⟨older,recent⟩ := ih (Ledger.step s r) next
    have eq : delta d.files next.files ++ d.files = next.files := new_files y s d r
    constructor
    · intro p hp
      exact older (eq ▸ List.mem_append_right _ hp)
    intro p hp
    rcases List.mem_append.mp hp with head | tail
    · unfold updates at head
      split at head
      · exact older (eq ▸ List.mem_append_left _ head)
      contradiction
    exact recent tail

variable {Q : ℕ} {α β γ A : Type} (tr : Stage.Trace Q M α β γ A) (n : ℕ)

def notes (i : ℕ) : Notes M :=
  ((Finset.univ : Finset (Fin M)).sort (· ≤ ·)).flatMap fun y ↦
    triggered y i (Ledger.init tr.anchor) State.empty (Meta.requests tr n)

theorem notes_mem : notes tr n i ⊆ Meta.allPapers tr n := by
  intro p hp
  obtain ⟨y,mem,hit⟩ := List.mem_flatMap.mp hp
  exact List.mem_flatMap.mpr ⟨y,mem,
    (retained y i (Ledger.init tr.anchor) State.empty (Meta.requests tr n)).2 hit⟩

theorem notes_cost : Fan.cost f (notes tr n i) =
    Fan.total f (Meta.token M) tr.anchor i (Meta.requests tr n) := by
  let bySite := fun y ↦ triggered y i (Ledger.init tr.anchor) State.empty (Meta.requests tr n)
  have flat (ys : List (Fin M)) : Fan.cost f (ys.flatMap bySite) =
      (ys.map (fun y ↦ Fan.cost f (bySite y))).sum := by
    induction ys with
    | nil => rfl
    | cons _ _ ih =>
      simp only [Fan.cost,List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
  change Fan.cost f ((_ : List (Fin M)).flatMap bySite) = _
  rw [flat,← List.sum_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  exact Finset.sum_congr rfl (fun _ _ ↦ triggered_cost ..)

end BeeKEMVariants.Dynamic.Delivery.Accounting
