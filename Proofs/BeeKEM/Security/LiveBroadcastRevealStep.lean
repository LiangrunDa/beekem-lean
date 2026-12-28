module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

def stage (I : Public.Inputs (User m) P) (a : User m) (d : Nat) : Public.State (User m) P :=
  (some (solo I a d),ledger a d)

def posted (I : Public.Inputs (User m) P) (a : User m) (d : Nat) : Public.State (User m) P :=
  (some (solo I a (d+1)),ledger a d)

def root (I : Public.Inputs (User m) P) (a : User m) (d : Nat) :=
  Round.address (solo I a d) a

theorem root_op (I : Public.Inputs (User m) P) (a : User m) (d : Nat) :
    (root I a d).op = d+1 := solo_rank I a d

theorem lookup (I : Public.Inputs (User m) P) (a : User m) (d : Nat) :
    Public.read (posted I a d) a (d+2) = some (root I a d) := by
  have addr := Round.lookup I (solo I a d) a
  rw [(solo_leader I a d).count,solo_rank] at addr
  have free : (a,d+2) ∉ (posted I a d).2 := after a d _ (Nat.lt_succ_self _)
  rw [Public.read, ite_eq_right free]
  exact addr

variable (D : Data (User m) (Draw P m q h) P (n+1)) (f : Transform (Draw P m q h) (n+1))
    (x : Draw P m q h) (t : Nat → Bits (n+1)) (w : Nat → Bool) (k : Nat)

local notation "I" => D.publicInputs x
local notation "act" => Common.Route.Adaptive.Prefix.actual D f x t w k
local notation "go" => follow D f x t w k

def value (a : User m) (d : Nat) := f x (d+1) (D.rootOutput x (root I a d))

def signal (a : User m) (d : Nat) : Signal P n :=
  (Warm.held I k a (d+1), some (value D f x a d))

variable (a : User m) (d : Nat)

theorem move (j : Nat) : (act j (stage I a d) (.update a)).1 = posted I a d :=
  (Growing.update I k (ledger a d) (solo_leader I a d).member).state

theorem snap (j : Nat) :
    (act j (posted I a d) (.compromise a)).1 = posted I a d ∧
      Warm.inspect (act j (posted I a d) (.compromise a)).2 = Warm.held I k a (d+1) :=
  ⟨rfl,rfl⟩

theorem answer (j : Nat) : act j (posted I a d) (.reveal a (d+2)) =
    (stage I a (d+1),.inr (some (value D f x a d))) := by
  simp only [Common.Route.Adaptive.Prefix.actual, Public.Inputs.plain, Public.fetch,
    Public.responseAt, lookup, Option.isSome_some, ↓reduceIte, Sum.map_inr, Option.map_some,
    root_op, value]
  rfl

theorem cost (room : d+1 ≤ q+1) :
    Common.Route.Adaptive.Prefix.required q (stage I a d) (.update a) = d+1 ∧
    Common.Route.Adaptive.Prefix.required q (posted I a d) (.compromise a) = d+1 ∧
    Common.Route.Adaptive.Prefix.required q (posted I a d) (.reveal a (d+2)) = d+1 := by
  have up := (solo_leader I a d).member
  refine ⟨?_,?_,?_⟩
  · simp only [Common.Route.Adaptive.Prefix.required, stage, Option.elim_some,
      Option.isSome_iff_exists.mpr up, ↓reduceIte, solo_rank, Repeated.slot_val room, Nat.add_sub_cancel]
  · simp only [Common.Route.Adaptive.Prefix.required, posted, Option.elim_some, solo_rank,
      Nat.add_sub_cancel, min_eq_right room]
  · simp only [Common.Route.Adaptive.Prefix.required, lookup, Option.elim_some, root_op,
      Repeated.slot_val room, Nat.add_sub_cancel]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
