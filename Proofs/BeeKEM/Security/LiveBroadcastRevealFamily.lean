module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealHistory
public import Proofs.BeeKEM.Security.CommonAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Family

open Common.Route.Adaptive.Prefix
open Common.Route (Tags)
open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {m n q h : Nat → Nat}

abbrev BitsN (n : Nat → Nat) := fun z ↦ n z+1
abbrev States (P : Nat → Suite) (n m : Nat → Nat) := fun z ↦ Trace (P z) (n z) (m z)
abbrev Raw (P : Nat → Suite) (n m : Nat → Nat) := ∀ z, Design (P z) (n z) (m z)
abbrev Tagged (P : Nat → Suite) (n m q : Nat → Nat) :=
  ∀ z, Tags (P z) (q z) → Design (P z) (n z) (m z)

variable (C : Raw P n m) (T : Tagged P n m q)

def raw : Actors P (BitsN n) m := fun z ↦ (C z).plan.player

def flex : Derived.Actors P (BitsN n) m q := fun z ↦ Design.play (T z)

def basic (q : Nat → Nat) : Auto.Basic P (States P n m) (BitsN n) m q (fun _ ↦ 1) where
  menu z _ := catalogue (m z) (n z) (q z)
  initial z _ _ := Span.others (C z).founder
  look z _ _ := (C z).plan.observe

def observed : Auto.Tagged P (States P n m) (BitsN n) m q (fun _ ↦ 1) where
  menu z _ := catalogue (m z) (n z) (q z)
  initial z _ := Design.start (T z)
  look z _ := Design.observers (T z)

def Fits (q : Nat → Nat) := ∀ z, (C z).plan.Fits (q z)
def FitsTags := ∀ z, Design.Fits (T z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z+1)}
    {S : ∀ z, Sources (P z) Unit}
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}

theorem raw_rare (ok : Fits C q) :
    Auto.ExceptionsRare (Auto.lift (basic C q)) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ raw C z) := by
  apply Auto.of_checked
  exact fun z k _ ↦ Design.checked (fun _ ↦ C z)
    (generate _ (q z) _ (hh z) (K z) (e z)) Data.unchanged k (fun _ ↦ ok z) (S z)

theorem flex_rare (ok : FitsTags T) :
    Auto.ExceptionsRare (observed T) hh K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) (flex T) := by
  apply Auto.of_checked
  exact fun z k _ ↦ Design.checked (T z) (generate _ _ _ (hh z) (K z) (e z))
    (Derived.transform (enc z) (decode z)) k (ok z) (S z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (n z+1)}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph fixed small room

theorem raw_main (ok : Fits C q) (G : Auto.OriginalGames m q h (fun _ ↦ 1) S e)
    (fit : G.Runs (Auto.rawTests (basic C q) hh e fill pad (raw C) false)) :
    UniformSmall (advantage m q h hh K e S (raw C)) ∧ Reliable m q h hh K e S (raw C) :=
  Auto.raw_rare v pm pq ph (PolyBound.const 1) fixed small room (basic C q)
    (fun z ↦ (C z).plan.limit_player (ok z)) (raw_rare C ok) G fit

theorem flex_main (ok : FitsTags T) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : Auto.DerivedGames m q h S enc)
    (fit : G.Runs (Auto.flexTests (observed T) hh enc fill pad (flex T) false)) :
    UniformSmall (Derived.advantage m q h hh K e S (flex T) enc decode) ∧
      Derived.Reliable m q h hh K e S (flex T) enc decode :=
  Auto.flex_rare v pm pq ph (PolyBound.const 1) fixed small room (observed T) parse
    (fun z ↦ Design.queries (T z) (ok z)) (flex_rare T ok) G fit

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
