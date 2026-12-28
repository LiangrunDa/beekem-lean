module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonPolicy
public import Proofs.BeeKEM.Security.CommonOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path

variable {m n q p more h : Nat} {a : User m}

def design (a : User m) (p more q k : Nat) :=
  (menu a p more q).design k (Common.all m)

theorem sound (a : User m) (p more q k : Nat) :
    Common.Sound (design a p more q k) (fun _ _ ↦ True) := by
  have ok := (menu a p more q).sound k (Common.all m)
  exact ⟨fun r t yes i v c _ ↦ ok.includes r t yes i v c rfl, ok.enough⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (S : Sources P Unit)
    {A : Derived.Tagged P n m q} (ok : ∀ tag, Policy a p more (A tag)) (room : edge p more ≤ q+1)

include ok room

theorem missed (k : Nat) (b : Bool) :
    Residual.missed (design a p more q k).ok hh K e f S A k b = 0 := by
  apply Residual.missed_eq_zero
  exact ae_of_all _ fun x y ↦ (ok (Derived.tags x)).chosen (generate m q h hh K e)
    f x y (fun _ ↦ b) k room

theorem gap (k : Nat) :
    Residual.gap (design a p more q k).ok hh K e f S A k = 0 := by
  change Residual.missed (design a p more q k).ok hh K e f S A k true -
    Residual.missed (design a p more q k).ok hh K e f S A k false = 0
  rw [missed hh K e f S ok room, missed hh K e f S ok room, sub_self]
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
