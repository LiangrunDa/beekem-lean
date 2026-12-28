module

public import Proofs.BeeKEM.PPT.Frontier.BeaconBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon

open Live Live.Wide Live.Wide.Select Levels
open Levels.Online.Adaptive (split_book front early_iff initial_lt focus_lt)

theorem first_lookup {P : Suite} {m q h : Nat} (fill : P.SK) (x : Draw P m q h)
    (inj : Function.Injective (Intake.initial x)) (u : User m) :
    Select.lookup fill (Select.book (Training.blank m q).leaves x) (Intake.initial x u) =
      (x.1 (Wide.init u)).2 := by
  let F := (Training.blank m q).leaves
  obtain ⟨tail,split⟩ := split_book F x 0
  rw [Select.lookup,split,List.find?_append]
  cases eq : (front F x 0).find? (fun y ↦ decide (y.1 = Intake.initial x u)) with
  | none =>
    have mem : x.1 (Wide.init u) ∈ front F x 0 :=
      List.mem_filterMap.mpr ⟨Wide.init u,early_iff.mpr (initial_lt u),rfl⟩
    exact (List.find?_eq_none.mp eq _ mem (decide_eq_true rfl)).elim
  | some r =>
    have key : r.1 = Intake.initial x u := by
      simpa only [decide_eq_true_eq] using List.find?_some eq
    obtain ⟨a,ha,hit⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some eq)
    rcases a with v | ⟨i,l⟩ | ⟨i,l⟩
    · have val : x.1 (Wide.init v) = r := Option.some.inj hit
      have same : v = u := inj ((congrArg Prod.fst val).trans key)
      subst v
      exact congrArg Prod.snd val.symm
    · exact nomatch (show (none : Option (Batch.Pair P)) = some r from hit)
    · exact ((Nat.not_lt_zero i.val) ((focus_lt l).mp (early_iff.mp ha))).elim

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon
