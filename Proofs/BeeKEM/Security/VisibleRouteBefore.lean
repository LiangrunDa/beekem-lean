module

public import Proofs.BeeKEM.Security.VisibleRouteBoundary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

open Agreement Phase.Private Phase.Private.Single

theorem before {P : Suite} {n m q : Nat} {i : Target.Choice m q}
    {A : Player P n m} (ok : Target.Before i A) : Target.Before i (run A) := by
  rw [← Prefix.zero]
  exact Prefix.before 0 ok

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {d : Target.Selectors m q} {T : Tagged P bits m q σ r}
    {A : Phase.Private.Original P bits m σ r}

theorem flex_before (ok : Target.FlexBefore d T) : Target.FlexBefore d (flex T) := by
  intro z j ids
  rw [flex_player]
  exact before (ok z j ids)

theorem raw_before (ok : Target.RawBefore d A) : Target.RawBefore d (raw A) := by
  intro z j
  rw [raw_player]
  exact before (ok z j)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
