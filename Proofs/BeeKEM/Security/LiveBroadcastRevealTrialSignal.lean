module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealTrialRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Common.Route (Initial)
open Proofs.BeeKEM.Security.Batch (Pair)
open Warm (Outcome End)
variable {m n p r q h k : Nat}

variable (hh : 0 < h) (deep : 1 < h) (K : Keys P) (e : P.SK ↪ Bits (n+1))
    (g : MapKey P (n+1)) (f : Transform (Draw P m q h) (n+1))
    (align : Wide.Select.Matches g e f) (x : Draw P m q h) (valid : Wide.Valid K x)
    (a : User m) (d : Nat)

local notation "D" => generate m q h hh K e
local notation "I" => Data.publicInputs (generate m q h hh K e) x
local notation "j" => Repeated.slot q (d+1)

def failed (test : Test P n) (g : MapKey P (n+1)) : Set (Bundle P) :=
  {b | test b.1.1 (g b.2.1 b.1.2.2) = false}

include valid

theorem held (pos : 0 < k) :
    (Warm.held I k a (d+1)).head? = some (row deep x j).1.1 := by
  rw [Warm.held_eq hh k a K e x valid (Nat.succ_pos _)]
  cases k with
  | zero => omega
  | succ k =>
    rw [Warm.reports, Common.Route.Adaptive.Meter.Past.pairs, List.ofFn_succ,
      List.cons_append, List.take_succ_cons]
    rfl

include align

theorem released :
    value D f x a d = g (row deep x j).2.1 (row deep x j).1.2.2 := by
  have height : (root I a d).tree.depth = 1 := by
    rw [root,Round.address]
    exact (solo_leader I a d).height
  rw [value,Data.rootOutput,root_op,height]
  change f x (d+1) (e (K.sk ((Wide.tape hh x j).key 1))) = _
  rw [align,Wide.tape]
  dsimp only
  rw [dite_eq_left deep,table,valid.1]
  rfl

theorem measured (test : Test P n) (pos : 0 < k) :
    passed test (signal D f x k a d) = false ↔ row deep x j ∈ failed test g := by
  have first := held hh deep K e x valid a d pos
  obtain ⟨xs,list⟩ := List.head?_eq_some_iff.mp first
  rw [signal,list,released hh deep K e g f align x valid a d]
  rfl

theorem quiet_eq (test : Test P n) (pos : 0 < k) (p : Nat) :
    quiet test (signal D f x k a) 0 p ↔
      ∀ l < p, row deep x (Repeated.slot q (l+1)) ∈ failed test g := by
  rw [quiet, Nat.zero_add]
  exact ⟨fun yes i lt ↦ (measured hh deep K e g f align x valid a i test pos).mp
    (yes i (Nat.zero_le _) lt), fun yes i _ lt ↦
      (measured hh deep K e g f align x valid a i test pos).mpr (yes i lt)⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial
