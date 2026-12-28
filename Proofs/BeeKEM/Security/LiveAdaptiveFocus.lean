module

public import Proofs.BeeKEM.Security.LiveAdaptiveFiltered
public import Proofs.BeeKEM.Security.FocusBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open MeasureTheory Wide Wide.Select
open Proofs.BeeKEM.Security.Batch.Path

variable {n m q h L k : Nat} {a b x : User m} {xs : List (User m)}
    {T : Interval.Offsets m L} {use : Focus.Access m} {A : Player P n m}

def Assigned (T : Interval.Offsets m L) (use : Focus.Access m)
    (a b : User m) (xs : List (User m)) : Prop :=
  let users := a :: b :: xs
  ∀ (j : Nat) (lt : j < users.length) (c : Nat), use users[j] c →
    ∃ r, T.person r = a ∧ T.gap r = xs.length + 1 + j

structure Restricted (T : Interval.Offsets m L) (use : Focus.Access m) (A : Player P n m) : Prop where
  reads : Public.Reads use A
  behavior : ∀ pk, ∃ (a b : User m) (xs : List (User m)) (p : Nat) (watch : Watch) (s : Rules (User m) P n),
    (a :: b :: xs).Nodup ∧ Assigned T use a b xs ∧ Observable a b xs p watch s ∧
    A (.inl (.ready pk)) = Continuation.player a b xs p watch s (.inl (.ready pk))

theorem assigned {I : Public.Inputs (User m) P} {p : Nat} {watch : Watch}
    {tr : Transcript (User m)} {i : Wide.Slot q} {c : Nat}
    (ok : Assigned T use a b xs) (run : Outcome I a b xs p watch tr)
    (chosen : use x c) (hc : Query.challenge x c (i.val+1) ∈ tr.log) : T.Allows i tr := by
  obtain ⟨_, _, _, _, _, trace⟩ := run
  obtain ⟨lo, val, ready⟩ := trace.interval (i := i) hc
  obtain ⟨left, right, pos⟩ := List.mem_zipIdx (trace.member hc)
  rw [pos] at chosen
  obtain ⟨r, who, delta⟩ := ok _ _ c chosen
  refine ⟨lo, a, ready, r, who, ?_⟩
  rw [val, delta]
  unfold target at left ⊢
  omega

theorem Restricted.protects {Ω : Type} (ok : Restricted T use A)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (x : Ω)
    (w : Nat → Bool) (y : Nat → Bits n) (k : Nat) (i : Wide.Slot q) :
    Focus.Protects (Focus.checks (Focus.select (T.menu q) k)) use k i
      (Public.visible ((D.derived f).game.run A k w (x,y))) := by
  obtain ⟨a, b, xs, p, watch, s, good, access, observable, eq⟩ := ok.behavior (D.initial x)
  let tr := (D.derived f).game.run A k w (x,y)
  have actual : tr = (D.derived f).game.run (Continuation.player a b xs p watch s) k w (x,y) :=
    congrArg ((D.derived f).game.execute k (x,y) w 0
      ((D.derived f).game.init k (x,y)).1) eq
  have result : Outcome (D.publicInputs x) a b xs p watch tr := by
    rw [actual]
    exact derived D f x y k w p watch s good observable
  intro u c chosen ask update score
  have hit := assigned (x := u) (i := i) access result chosen ask
  let C := T.menu q
  have wallet : C.CoversWallet k i tr :=
    C.coversWallet_of_roster (C.coversRoster_of_required (hit.cover k))
      (Timing.actual_derived D k (x,y) w A f) score.1 ⟨u,c,ask⟩ ⟨u,update⟩
  exact (C.coversWallet_iff k i tr).mp wallet

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (S : Sources P Unit)

theorem safe {A : Derived.Tagged P n m q} {access : (Wide.Slot q → P.PK) → Focus.Access m}
    (ok : ∀ tag, Restricted T (access tag) (A tag)) (k : Nat) :
    Focus.Safe (Focus.checks (Focus.select (T.menu q) k)) hh K e f S A k := by
  refine ⟨access, fun tag ↦ (ok tag).reads, ae_of_all _ ?_⟩
  exact fun x i y ↦ (ok (Derived.tags x)).protects (generate m q h hh K e)
    f x (fun _ ↦ false) y k i

theorem Restricted.safe (ok : Restricted T use A) (k : Nat) :
    Focus.Safe (Focus.checks (Focus.select (T.menu q) k)) hh K e f S (fun _ ↦ A) k :=
  Filtered.safe hh K e f S (access := fun _ ↦ use) (fun _ ↦ ok) k

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
