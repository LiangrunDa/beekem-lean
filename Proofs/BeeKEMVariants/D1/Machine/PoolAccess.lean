module

public import Proofs.BeeKEMVariants.D1.Machine.PoolNodes

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M peak : ℕ} {g h : Variants.C1.History (Fin M)} {s t : View}
    {idx : Range.Index} {a : Item M} {f : RosterTree.Generation (Key M)}
    {p : Table M}

def query (a : Item M) : Fin M :=
  match a.event with
  | .join x | .remove _ x => x
  | _ => a.event.author

theorem plan_one (p : Table M) (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M) :
    plan idx (read p) ds a = plan idx (fun _ ↦ read p (query a)) ds a := by
  unfold plan query
  cases a.event with
  | join x =>
    simp only [Edit.activate]
  | remove y x =>
    simp only [Edit.remove]
  | _ => rfl

theorem tree_one (p : Table M) (f : RosterTree.Generation (Key M)) (idx : Range.Index)
    (ds : Fin M → ℕ) (a : Item M) :
    RosterTree.run f idx (read p) ds a =
      RosterTree.run f idx (fun _ ↦ read p (query a)) ds a := by
  unfold RosterTree.run
  rw [plan_one]

def active (p : Table M) (latest : Fin M → ℕ) (x : Fin M) : Option ℕ :=
  (read p x).map fun _ ↦ latest x

theorem Linked.active_eq (link : Linked p f g s peak) (x : Fin M) :
    active p (last g s) x = Roster.address g s x := by
  rw [active,link.same,binding]
  by_cases yes : Policy.active g.dag g.event s x = true
  · obtain ⟨i,hit⟩ := Roster.address_exists.mpr (Policy.active_iff.mp yes)
    rw [hit,ite_eq_left yes,last,(Roster.address_iff.mp hit).2]
    rfl
  · rw [ite_eq_right yes,Roster.address_none.mpr (mt Policy.active_iff.mpr yes)]
    rfl

theorem latest_update (result : HotRoster.Result g s idx a h t) :
    last h t = match a.event.row with
      | none => last g s
      | some y => Function.update (last g s) y a.slot :=
  result.addr.symm.trans (rekey_one _ _)

theorem count_update (result : HotRoster.Result g s idx a h t) :
    drops h t = match Boundary.target a.event with
      | none => drops g s
      | some y => Function.update (drops g s) y (drops g s y + 1) :=
  result.count.symm.trans (recount_one _ _)

end BeeKEMVariants.Dynamic.D1Pool
