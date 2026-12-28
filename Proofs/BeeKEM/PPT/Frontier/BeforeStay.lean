module

public import Proofs.BeeKEM.PPT.Frontier.BeforeState

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Before

open Live

variable {U : Type} {P : Suite} [DecidableEq U]

theorem stays (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (r : Request U)
    (old : empty s.1) (ok : plain s.1 r = true) : empty (I.plain k s r).state.1 := by
  rcases s with ⟨_|g,used⟩
  · cases r with
    | create u xs =>
      cases xs
      · exact fun _ ↦ rfl
      · exact old
    | _ => exact old
  cases r with
  | add u x | remove u x =>
    simp only [Public.Inputs.plain,Public.Inputs.process]
    split
    · intro j
      simp only [Network.isUpdate,Public.Group.publish,Public.Group.network]
      by_cases same : j = g.rank
      · rw [ite_eq_left same]
      · rw [ite_eq_right same]
        exact old j
    · exact old
  | update u =>
    have no : ((g.tree u).key u).isSome = false := by simpa [plain] using ok
    simp only [Public.Inputs.plain,Public.Inputs.process,no,Bool.false_eq_true,ite_false]
    exact old
  | deliver u c x =>
    change empty (g.deliver u c x).state
    unfold Public.Group.deliver
    split
    · exact old
    · split
      · split <;> exact old
      · exact old
  | create _ xs => cases xs <;> exact old
  | _ => exact old

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Before
