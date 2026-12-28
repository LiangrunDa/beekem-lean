module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsReject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace TurnEvents

open Names (mandatory)
open LeafChoice (blocked)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

def rejected (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Turns.reject (Varying.positive q z) k (d z).2.2.1

def pending (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ rejected d z k t ∨ p z k t

theorem same (d : Target.Selectors m q) : RealIff q (overdue d) (rejected d) :=
  fun z k pos _ t run ↦ (denied_overdue d z k pos t run.log).symm.trans
    (Turns.denied_iff run.log)

theorem exclusive (yes : Attention.eligible d z k t) : ¬ rejected d z k t :=
  fun bad ↦ ((Turns.denied_iff yes.2.1.log).mpr bad).2 yes.2.2.2.2

def low (d : Target.Selectors m q) (r a : Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    min (mandatory (Varying.positive q z) i t).card (blocked k t).card ≤ r ∧
      (Activity.earlier i t).card ≤ Nat.log (3*height q z) (z^a+1)

def counts (d : Target.Selectors m q) (r a : Nat) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t → ¬ rejected d z k t ∧ low d r a z k t

def shielded (d : Target.Selectors m q) (r a : Nat) : PublicEvent m :=
  fun z k t ↦
    let hh := Varying.positive q z
    let i := (d z).2.2.1
    Shapes.needs d z k t → Turns.ordered t ∧ ¬ TracePlan.Unrotated hh i t ∧
      Turns.covered hh i t ∧ low d r a z k t

theorem safe_sub (pm : PolyBound m) (d : Target.Selectors m q) (r a : Nat) :
    RealSub q (exceptFor (Prefixes.safe d (Prefixes.price pm r a))) (exceptFor (counts d r a)) := by
  intro z k _ _ t run bad ok
  apply bad
  intro need
  obtain ⟨free,small,few⟩ := ok need
  exact Turns.clean_sufficient run need.1 (fun no ↦ free ⟨need.1,no⟩) small few

theorem shield_sub (pm : PolyBound m) (d : Target.Selectors m q) (r a : Nat) :
    RealSub q (exceptFor (Prefixes.safe d (Prefixes.price pm r a))) (exceptFor (shielded d r a)) := by
  intro z k pos le t run bad ok
  apply safe_sub pm d r a z k pos le t run bad
  intro need
  obtain ⟨order,ready,all,few⟩ := ok need
  exact ⟨fun no ↦ ((Turns.denied_iff run.log).mpr no).2
    (Turns.covered_free run need.1 pos order ready all),few⟩

theorem extends_counts (d : Target.Selectors m q) (r a : Nat) :
    RealSub q (Prefixes.counts d r a) (counts d r a) := by
  intro z k _ _ t run ok need
  obtain ⟨reg,free,small,few⟩ := ok need
  refine ⟨fun no ↦ ((Turns.denied_iff run.log).mpr no).2
    ((Names.checked_iff run need.1 reg).mpr free),?_,few⟩
  rwa [SplitRows.mandatory_eq run need.1 reg]

end TurnEvents

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
