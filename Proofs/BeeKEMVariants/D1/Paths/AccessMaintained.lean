module

public import Proofs.BeeKEMVariants.D1.Paths.AccessEndpoint

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x y : Fin M} {q : Fin Q}
  (tr : Stage.Trace Q M α β γ A)
  {orders : Fin M → Fin Q → List ℕ} {pos : 0 < Q}

def Schedules (orders : Fin M → Fin Q → List ℕ) (n : ℕ) :=
  ∀ x, Schedule tr x (orders x) n

theorem canonical_schedule (n : ℕ) :
    Schedules tr (chronological tr) n := fun x ↦ scheduled tr x n

def positions (orders : Fin M → Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q)
    (x : Fin M) := allocation tr x (orders x) n pos

def locations (orders : Fin M → Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) (x : Fin M) :=
  directory tr (positions tr orders n pos x) (orders x) n

def resolve (orders : Fin M → Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) :
    Maintained.Resolve M :=
  fun x nm ↦ (((locations tr orders n pos x).find nm).map Fin.val).getD 0

def refs (orders : Fin M → Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) :=
  Maintained.handles tr (resolve tr orders n pos)

def inputs (orders : Fin M → Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) :=
  Maintained.traffic tr (Maintained.untouched tr.anchor)
    (resolve tr orders n pos) (Maintained.remote tr)

def current (orders : Fin M → Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) :=
  Maintained.localAt tr (refs tr orders n pos) (inputs tr orders n pos) n

theorem actual_current (orders : Fin M → Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) (le : n ≤ Q) :
    Maintained.Exact tr (current tr orders n pos) (refs tr orders n pos) n :=
  Maintained.running tr _ _ _ n le

theorem handle (le : n ≤ Q) (sched : Schedules tr orders n) (pos : 0 < Q)
    (got : i ∈ (tr.base n).state.hist.inbox x) :
    refs tr orders n pos x i = (positions tr orders n pos x i).val := by
  have mem := (tr.base n).state.hist.sub x got
  have nz := (tr.base n).state.hist.positive i mem
  have eq := Head.LocalName.address_stable (tr.sound n le).valid (tr.later le le_rfl) mem
  have ready := (indexed (positions tr orders n pos x) le (sched x)).found i got
  simp only [refs,Maintained.handles,ite_eq_right nz.ne',eq,resolve,locations,ready,
    Option.map_some,Option.getD_some]

theorem current_slot (le : n ≤ Q) (sched : Schedules tr orders n) (pos : 0 < Q)
    (x y : Fin M) :
    let g := (tr.base n).state.hist
    ((current tr orders n pos).sites x).current y =
      (Roster.address g (g.inbox x) y).map (fun j ↦ (positions tr orders n pos x j).val) := by
  dsimp only
  rw [(actual_current tr orders n pos le).current tr]
  cases row : Roster.address (tr.base n).state.hist ((tr.base n).state.hist.inbox x) y with
  | none => rfl
  | some i =>
    have got := (Roster.address_row row).1
    exact congrArg some (handle tr le sched pos got)

theorem local_list (le : n ≤ Q) (sched : Schedules tr orders n) (pos : 0 < Q) (x : Fin M) :
    let g := (tr.base n).state.hist
    ((current tr orders n pos).sites x).snapshot.1 =
      Address.list (positions tr orders n pos x) (Stage.listAt g (g.inbox x)) := by
  dsimp only
  rw [((actual_current tr orders n pos le).snapshot tr x).1]
  apply List.map_congr_left
  intro i id
  have hit := List.mem_toFinset.mpr id
  rw [(Stage.listAt_spec _).2] at hit
  exact handle tr le sched pos (Finset.mem_filter.mp hit).1

end BeeKEMVariants.Dynamic.D1Access
