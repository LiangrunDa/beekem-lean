module

public import Proofs.BeeKEM.Security.LiveGrowingResponses
public import Proofs.BeeKEM.Security.LaterMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.All

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Wide

section One

variable {P : Suite} {n q h : Nat}

abbrev People (m : Nat) := User (m+1)
abbrev second (m : Nat) : People m := (0 : Fin (m+1)).succ
def guests (m : Nat) : List (People m) := ((List.finRange m).map Fin.succ).map Fin.succ

theorem roster (m : Nat) : 0 :: second m :: guests m = List.finRange (m+2) := by
  rw [List.finRange_succ, List.finRange_succ]
  rfl

theorem distinct (m : Nat) : (0 :: second m :: guests m).Nodup := by
  rw [roster]
  exact List.nodup_finRange _

theorem covers {m : Nat} (u : People m) : u ∈ 0 :: second m :: guests m := by
  rw [roster]
  exact List.mem_finRange u

theorem size (m : Nat) : (guests m).length = m := by simp [guests]

def strategy (m r : Nat) (guess : Live.Wave.Round.Judge (People m) P n) : Player P n (m+1) :=
  Growing.player 0 (second m) (guests m) r guess

theorem bound (m r : Nat) (guess : Live.Wave.Round.Judge (People m) P n) :
    Game.QueryBound (strategy m r guess) (cost m r + 1) := by
  simpa only [size, strategy] using Growing.bound 0 (second m) (guests m) r guess

theorem ready (m r : Nat) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P (m+1) (cost m r) h) n)
    (guess : Live.Wave.Round.Judge (People m) P n) (k : Nat)
    (x : Draw P (m+1) (cost m r) h) :
    Wide.Later.Ready hh K e f (strategy m r guess) k x :=
  Growing.ready hh K e f r guess (distinct m) k x (by rw [size])

end One

abbrev count (m : Nat → Nat) := fun z ↦ m z + 1
abbrev budget (m r : Nat → Nat) := fun z ↦ cost (m z) (r z)
abbrev height (m r : Nat → Nat) := fun z ↦ Nat.clog 2 (budget m r z + 2) + 1
abbrev positive (m r : Nat → Nat) : ∀ z, 0 < height m r z := fun _ ↦ Nat.succ_pos _

theorem room (m r : Nat → Nat) (z : Nat) : Nat.clog 2 (budget m r z + 2) < height m r z :=
  Nat.lt_succ_self _

variable {m r : Nat → Nat}

theorem height_poly (pm : PolyBound m) (pr : PolyBound r) : PolyBound (height m r) :=
  ((cost_poly pm pr).add (PolyBound.const 2)).clog_two.add (PolyBound.const 1)

abbrev Judges (P : Nat → Suite) (bits m r : Nat → Nat) :=
  ∀ z, (Wide.Slot (budget m r z) → (P z).PK) → Live.Wave.Round.Judge (People (m z)) (P z) (bits z)

variable {P : Nat → Suite} {bits : Nat → Nat} (guess : Judges P bits m r)

def actors : Derived.Actors P bits (count m) (budget m r) :=
  fun z tag ↦ strategy (m z) (r z) (guess z tag)

theorem queries (z : Nat) (tag : Wide.Slot (budget m r z) → (P z).PK) :
    Game.QueryBound (actors guess z tag) (budget m r z + 1) :=
  bound _ _ _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (enc : ∀ z, (P z).DK → Bits (bits z))
    (decode : ∀ z, Bits (bits z) → (P z).SK)

theorem scope (z k : Nat) :
    Wide.Later.Scope (positive m r z) (K z) (e z) (enc z) (decode z) (S z) (actors guess z) k :=
  ae_of_all _ fun x ↦ ready _ _ _ _ _ _ _ _ x

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat}

local notation "M" => count m
local notation "Q" => budget m r
local notation "H" => height m r
local notation "hh" => positive m r
abbrev Random (P : Nat → Suite) (bits m r : Nat → Nat) :=
  Flex.Random P (Varying.Tapes P bits (count m) (budget m r) (height m r)) bits (height m r)
    (sizes (count m) (budget m r) (height m r))

variable {fastH : Batch.NikePrograms P (Random P bits m r) → Prop}
    {fastE : Batch.SePrograms P (Random P bits m r) → Prop}
    {K e S enc decode}

theorem main (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pr : PolyBound r)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Flex.batch (Varying.inputs M Q H S bits) bits H (sizes M Q H) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (Flex.batch (Varying.inputs M Q H S bits) bits H (sizes M Q H) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (allowedH : fastH (Flex.Twin.left (Wide.Later.plans M Q H hh fill (actors guess) enc pad)))
    (allowedE : fastE (Flex.Twin.right (Wide.Later.plans M Q H hh fill (actors guess) enc pad))) :
    UniformSmall (Derived.advantage M Q H hh K e S (actors guess) enc decode) ∧
      Derived.Reliable M Q H hh K e S (actors guess) enc decode :=
  Wide.Later.of_scope parse v (pm.add (PolyBound.const 1)) (cost_poly pm pr)
    (height_poly pm pr) fixed small (queries guess) (room m r)
    (fun z k _ ↦ scope guess K e S enc decode z k) independent uniformKey lengths
    nike se allowedH allowedE

end Proofs.BeeKEM.Security.Live.Growing.All
