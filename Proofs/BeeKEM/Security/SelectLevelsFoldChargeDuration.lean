module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeHard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable {W : Law m} {d : Target.Selectors m q} {p v : PublicEvent m}
    {R : Nat → Nat} {z k : Nat} {t : Transcript (User (m z))}

variable {B : Nat → Rules m q} {D : Nat → Source m q}

namespace Hard

variable (u : Hard B D d R z k t)
include u

theorem counters : R z < (RunBook.counters t).card :=
  u.high.trans_le (RunBook.price_counters u.full u.eligible.2.2.1)

theorem related :
    R z < (exposed t).card + (RunBook.billed (Varying.positive q z) k (d z).2.2.1 t).card := by
  have log := u.eligible.2.2.1
  rw [← RunBook.affected_eq log u.eligible.1]
  exact u.high.trans_le (RunBook.price_billed log u.eligible.2.2.2.2)

theorem personal :
    R z < (exposed t).card + (history (exposed t) (d z).2.2.1 t).card / (k+1) :=
  u.high.trans_le (RunBook.price_history u.eligible.2.2.1 u.eligible.2.2.2.2 u.full u.eligible.1)

theorem exposure :
    R z < (exposed t).card + (d z).2.2.1.val / (k+1) :=
  u.high.trans_le (RunBook.price_window u.eligible.2.2.1 u.eligible.2.2.2.2 u.full)

theorem errors {j : Nat} (hj : j ≤ R z) (a : Fin ((B j).size z)) :
    R z < (wrong ((B j).entry z k a) (Varying.positive q z) k (d z).2.2.1 t).card +
      (d z).2.2.1.val / (k+1) :=
  (u.edits j hj a).trans_le
    (RunBook.expense_window u.eligible.2.2.1 u.eligible.2.2.2.2 u.full _)

theorem duration {a : Nat} (few : (exposed t).card + a ≤ R z) :
    (a+1)*(k+1) ≤ (history (exposed t) (d z).2.2.1 t).card ∧
      (a+1)*(k+1) ≤ (d z).2.2.1.val := by
  have le := Nat.lt_of_add_lt_add_left (few.trans_lt u.personal)
  have mul := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp le
  exact ⟨mul,mul.trans ((RunBook.history_le ..).trans
    (RunBook.earlier_le u.eligible.2.2.1 u.eligible.2.2.2.2))⟩

end Hard

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
