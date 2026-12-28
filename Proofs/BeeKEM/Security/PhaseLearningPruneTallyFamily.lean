module

public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

open Wide.Select.Lottery.Retry (mean_const)

abbrev Ticket (bits q N w t : Nat → Nat) (z : Nat) :=
  Fin (size w t z) × Seeds bits q N z × Fin (w z)

def ballot (C : Plans bits m q N B W) (Y : Joint.Records bits m q N w)
    (pw : ∀ z, 0 < w z) (t : Nat → Nat) (z k : Nat) (b : Bool)
    (r : Ticket bits q N w t z) : Bool :=
  vote k (C z k r.2.1) (Y z k r.2.1) (pw z) (t z) r.1.val b r.2.2

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)
    (X : Drawers P m q h w)
    (pw : ∀ z, 0 < w z) (t : Nat → Nat)

def poll (z k : Nat) : Bool → Ticket bits q N (widthOf bits q w) t z → Bool :=
  ballot C (Joint.records J hh K e f A X) (width_pos bits q pw) t z k

variable {J hh K e S f A X}
variable (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (src : Exact X S)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include lim src

theorem remainder_eq (z k : Nat) :
    remainder J hh K e S f A C X pw t z k = margin (poll J hh K e f A C X pw t z k) := by
  rw [margin_three]
  unfold remainder Randomize.avg Joint.averageBalance
  apply congrArg mean
  funext i
  apply congrArg mean
  funext u
  have eq := Joint.joint_law k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun j ↦ stage (J z) k u (A z j)) (src z) (fun j ↦ stage_limit k (J z) u (lim z j))
  exact exact_balance k _ _ _ _ (C z k u) (Joint.records J hh K e f A X z k u) eq
    (width_pos bits q pw z) (t z) i.val

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally
