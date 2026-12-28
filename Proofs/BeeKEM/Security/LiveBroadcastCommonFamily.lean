module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonZero

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Family

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Residual (magnitude rawPart flexPart)
open scoped ENNReal

variable {P : Nat → Suite} {bits m p more q h : Nat → Nat} {a : ∀ z, User (m z)}

def series (a : ∀ z, User (m z)) (p more q : Nat → Nat) :
    Common.Series m q (fun _ ↦ 1) (fun _ ↦ 1) :=
  fun z k ↦ design (a z) (p z) (more z) (q z) k

structure Allowed (a : ∀ z, User (m z)) (p more : Nat → Nat)
    (A : Derived.Actors P bits m q) : Prop where
  limit : ∀ z tag, Game.QueryBound (A z tag) (q z+1)
  room : ∀ z, edge (p z) (more z) ≤ q z+1
  behavior : ∀ z tag, Policy (a z) (p z) (more z) (A z tag)

structure Original (a : ∀ z, User (m z)) (p more q : Nat → Nat) (B : Actors P bits m) : Prop where
  limit : ∀ z, Game.QueryBound (B z) (q z+1)
  room : ∀ z, edge (p z) (more z) ≤ q z+1
  behavior : ∀ z, Policy (a z) (p z) (more z) (B z)

variable {A : Derived.Actors P bits m q} {B : Actors P bits m}

theorem Original.tagged (ok : Original a p more q B) :
    Allowed (q := q) a p more (fun z _ ↦ B z) :=
  ⟨fun z _ ↦ ok.limit z, ok.room, fun z _ ↦ ok.behavior z⟩

theorem raw_valid (a : ∀ z, User (m z)) (p more q : Nat → Nat) (B : Actors P bits m)
    (z k : Nat) (_ : 1 ≤ k) :
    ∃ use, Common.Sound (series a p more q z k) use ∧ Public.Reads use (B z) :=
  ⟨_,sound _ _ _ _ _, Public.Reads.all _⟩

theorem flex_valid (a : ∀ z, User (m z)) (p more : Nat → Nat) (A : Derived.Actors P bits m q)
    (z k : Nat) (_ : 1 ≤ k) :
    ∃ use, Common.Sound (series a p more q z k) use ∧ ∀ tag, Public.Reads use (A z tag) :=
  ⟨_,sound _ _ _ _ _, fun _ ↦ Public.Reads.all _⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

theorem raw_zero (ok : Original a p more q B) :
    rawPart q (Common.rules (series a p more q)) hh K e S B = fun _ _ ↦ 0 :=
  funext fun z ↦ funext fun k ↦ gap (hh z) (K z) (e z) Data.unchanged (S z)
    (A := fun _ ↦ B z) (fun _ ↦ ok.behavior z) (ok.room z) k

theorem raw_small (ok : Original a p more q B) :
    UniformSmall (magnitude (rawPart q (Common.rules (series a p more q)) hh K e S B)) := by
  rw [raw_zero hh K e S ok]
  exact ⟨_, Negligible.zero, fun z k _ ↦ by simp [magnitude]⟩

variable (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)

theorem flex_zero (ok : Allowed a p more A) :
    flexPart (Common.rules (series a p more q)) hh K e S A enc decode = fun _ _ ↦ 0 :=
  funext fun z ↦ funext fun k ↦ gap (hh z) (K z) (e z) (Derived.transform (enc z) (decode z)) (S z)
    (A := A z) (ok.behavior z) (ok.room z) k

theorem flex_small (ok : Allowed a p more A) :
    UniformSmall (magnitude (flexPart (Common.rules (series a p more q)) hh K e S A enc decode)) := by
  rw [flex_zero hh K e S enc decode ok]
  exact ⟨_, Negligible.zero, fun z k _ ↦ by simp [magnitude]⟩

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
