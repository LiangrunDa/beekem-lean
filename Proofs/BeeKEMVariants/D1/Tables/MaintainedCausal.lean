module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName HistoryPull.Named
open D1Wire.Meta (token archiveHeaders papers pool)

theorem empty_site (x : Fin M) : (online tr 0).sites x = blank M 0 := rfl

theorem resume (b : Fin Q) :
    online tr (b.val+1) = (online tr b.val).push (creation tr b) (stream tr b) :=
  local_step tr _ _ _

theorem handle_at (n : Nat) (le : n ≤ Q) (loc : Resolve M) (x : Fin M)
    (old : i ∈ (tr.base n).state.hist.seen) :
    handles tr loc x i = loc x (address (tr.base n).state i) := by
  have pose := address_stable (tr.sound n le).valid (Home.progress tr le le_rfl) old
  rw [handles,ite_eq_right (Nat.ne_of_gt ((tr.base n).state.hist.positive i old)),pose]

theorem unique_slot (n : Nat) (le : n ≤ Q) (x : Fin M)
    (left : i ∈ (tr.base n).state.hist.seen) (right : j ∈ (tr.base n).state.hist.seen)
    (eq : handles tr (names M) x i = handles tr (names M) x j) : i = j := by
  rw [handle_at tr n le _ _ left,handle_at tr n le _ _ right,names,names,Nat.pair_eq_pair] at eq
  exact address_injective (tr.sound n le).valid left right
    (Prod.ext (Fin.ext eq.1) eq.2)

theorem observed (n : Nat) (le : n ≤ Q) (x : Fin M) :
    let st := (tr.base n).state
    let g := st.hist
    let slots := names M x ∘ address st
    let z := (online tr n).sites x
    z.snapshot.1 = (Stage.listAt g (g.inbox x)).map slots ∧
      (∀ y, z.current y = (Roster.address g (g.inbox x) y).map slots) ∧
      z.capacity = peak tr n x := by
  have certified := (prefix_at tr n le).current
  let g := (tr.base n).state.hist
  refine ⟨?_,?_,certified.peak _⟩
  · rw [(certified.snapshot tr x).1]
    apply List.map_congr_left
    intro i hi
    have mem : i ∈ Roster.roster g (g.inbox x) := by
      rw [← (Stage.listAt_spec _).2]
      exact List.mem_toFinset.mpr hi
    exact handle_at tr n le _ _ (g.sub _ (Roster.roster_sub g (g.inbox x) mem))
  intro y
  rw [certified.current tr x y]
  cases hit : Roster.address (tr.base n).state.hist ((tr.base n).state.hist.inbox x) y with
  | none => rfl
  | some j =>
    exact congrArg some (handle_at tr n le _ _ (g.sub _ (Roster.address_row hit).1))

end BeeKEMVariants.Dynamic.Maintained
