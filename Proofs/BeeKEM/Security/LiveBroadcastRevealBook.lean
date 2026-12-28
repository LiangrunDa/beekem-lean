module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmStopFamily
public import Proofs.BeeKEM.Security.CommonAutoCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

section

variable {R : Type} [DecidableEq U] (used : Finset (U × Nat))

def available : Request U → Prop
  | .reveal u c | .challenge u c => (u,c) ∉ used
  | _ => True

def separate : Strategy U R → Prop
  | .stop _ => True
  | .ask r next => available used r ∧ ∀ y, separate (next y)

def reserve (s : Public.State U P) : Public.State U P := (s.1,s.2 ∪ used)

def copy (y : Public.Frame U P) : Public.Frame U P := {y with state := reserve used y.state}

theorem fetch (s : Public.State U P) {u : U} {c : Nat} (free : (u,c) ∉ used) :
    Public.fetch (reserve used s) u c = copy used (Public.fetch s u c) := by
  have same : Public.read (reserve used s) u c = Public.read s u c := by
    simp [Public.read, reserve, free]
  simp only [Public.fetch, same]
  simp only [reserve, copy]
  split
  · rw [Finset.insert_union]
  · rfl

theorem plain (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (r : Request U)
    (free : available used r) :
    I.plain k (reserve used s) r = copy used (I.plain k s r) := by
  cases r <;> first | rfl | exact fetch used s free

end

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

theorem same (used : Finset (User m × Nat)) (j : Nat) (s : Public.State (User m) P)
    (b : Strategy (User m) (Response (User m) P n)) (free : separate used b) :
    (follow D f x t w k j (reserve used s) b).2 = (follow D f x t w k j s b).2 := by
  induction b generalizing j s with
  | stop => rfl
  | ask r next ih =>
    have run := plain used (D.publicInputs x) k s r free.1
    rw [follow, follow]
    simp only [Common.Route.Adaptive.Prefix.actual, run, copy, Public.responseAt]
    rw [ih _ (j+r.cost) _ (free.2 _)]
    cases r <;> rfl

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
