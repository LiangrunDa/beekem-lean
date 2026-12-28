module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicKeys
public import Proofs.BeeKEM.Security.CommonRouteReject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path

abbrev Named (P : Suite) (m q limit : Nat) := (Wide.Slot q → P.PK) → Early P m limit

variable {n m q h limit more : Nat} {a : User m} {A : Derived.Tagged P n m q}

def route (select : Named P m q limit) :
    Common.Route.Branch P m q h (Fin (limit+1)) :=
  fun x ↦ select (Derived.tags x) (fun u ↦ table x (Wide.init u))

def design (a : User m) (more q k : Nat) (j : Fin (limit+1)) :
    Common.Design m q k 1 1 := CommonRound.design a j.val more q k

theorem sound (a : User m) (more q k : Nat) (j : Fin (limit+1)) :
    Common.Sound (design a more q k j) (fun _ _ ↦ True) :=
  CommonRound.sound _ _ _ _ _

theorem common (a : User m) (more q k : Nat) (s : Fin 1) (i j : Fin (limit+1)) :
    (Common.cell (design a more q k i) s).mask.initial =
      (Common.cell (design a more q k j) s).mask.initial := rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (S : Sources P Unit)
    {select : Named P m q limit}
    (ok : ∀ tag, Policy a more (select tag) (A tag)) (room : edge limit more ≤ q+1)

include ok room

theorem full (k : Nat) :
    Common.Route.Full (route select) (design a more q k) (generate m q h hh K e) f A S :=
  ae_of_all _ fun x t ↦ (ok (Derived.tags x)).chosen (generate m q h hh K e)
    f x t (fun _ ↦ false) k room

theorem zero (k : Nat) (b : Bool) :
    Common.Route.missed (route select) (design a more q k) (generate m q h hh K e) f A S b = 0 :=
  Common.Route.zero _ _ _ _ _ _ (full hh K e f S ok room k) b

omit ok in
theorem full_original {B : Player P n m} {pick : Early P m limit} (plan : Policy a more pick B)
    (k : Nat) :
    Common.Route.Full (route (q := q) (fun _ ↦ pick)) (design a more q k) (generate m q h hh K e)
      Data.unchanged (fun _ ↦ B) S :=
  full hh K e Data.unchanged S (select := fun _ ↦ pick) (A := fun _ ↦ B)
    (fun _ ↦ plan) room k
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
