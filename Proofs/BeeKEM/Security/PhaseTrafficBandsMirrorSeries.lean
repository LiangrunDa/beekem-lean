module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

namespace Example

open Live.Growing Live.Growing.RepeatedRecovery
open Broadcast.CommonRound
open IdealSecret
variable {P : Suite} {p n : Nat} {xs : List (User m)} {w : Watch}
    {u : User m} {z : Public.Group (User m) P} {y : Query (User m)}

local notation "team" => a :: b :: xs
local notation "startOp" => Growing.RepeatedRecovery.target p xs.length

namespace Meter

open Live.Wave
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Syntax (BatchCase)

open MeasureTheory Batch.Path
open Common.Pack.Meter (Bundle)
open Wide.Select.Meter.Actor (DerivedCode originals tagged)
open Wide.Select.Lottery (RawPolicy FlexPolicy)

structure Setup (P : Suite) (n m : Nat) where
  batch : BatchCase m
  decide : Decisions P n m

namespace Setup

variable (A : Setup P n m) {u : Nat}

def Fits (q r u : Nat) : Prop :=
  budget A.batch ≤ q ∧ places A.batch ≤ r ∧ Within A.decide q u

def run := machine A.batch A.decide

def player := strategy A.batch (route A.decide) (judge A.decide)

theorem Fits.cost {A : Setup P n m} (good : A.Fits q r u) :
    A.run.Within (q+1) (price u) := fast _ _ good.2.2

theorem Fits.eq {A : Setup P n m} (good : A.Fits q r u) :
    A.run.player (q+1) = A.player := Meter.player _ _ (Nat.succ_le_succ good.1)

theorem Fits.test {A : Setup P n m} (good : A.Fits q r u) {Ω : Type}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat) (pos : 0 < k)
    (w : Nat → Bool) (v : Ω) (bits : Nat → Bits n) :
    let t := Public.visible ((D.derived f).game.run (A.run.player (q+1)) k w (v,bits))
    Game.Accept k true t → Test r q k t := by
  rw [good.eq]
  intro t ok
  have valid := tested D f k w v bits A.batch (route A.decide) (judge A.decide) good.1 pos ok
  exact ⟨valid.1,valid.2.trans good.2.1⟩

end Setup

abbrev States (P : Nat → Suite) (bits m : Nat → Nat) := fun z ↦ St (P z) (bits z) (m z)
abbrev Direct (P : Nat → Suite) (bits m : Nat → Nat) := ∀ z, Setup (P z) (bits z) (m z)
abbrev Announced (P : Nat → Suite) (bits m q : Nat → Nat) :=
  ∀ z, (Wide.Slot (q z) → (P z).PK) → Tick (Setup (P z) (bits z) (m z))

variable {P : Nat → Suite} {bits m q h u : Nat → Nat}
    (A : Direct P bits m) (B : Announced P bits m q)

def rawCode : Actor.Original P bits m (States P bits m) := fun z ↦ (A z).run

def flexCode : DerivedCode P bits m q (States P bits m) :=
  fun z tags ↦ let a := B z tags; ⟨a.value.run,a.steps+2⟩

def Fast (q : Nat → Nat) (r : Nat) (u : Nat → Nat) :=
  ∀ z, (A z).Fits (q z) r (u z)

def FastTags (r : Nat) (u : Nat → Nat) :=
  ∀ z tags, (B z tags).steps ≤ u z ∧ (B z tags).value.Fits (q z) r (u z)

theorem raw_price (ok : Fast A q r u) : Actor.RawPrice q (fun z ↦ price (u z)) (rawCode A) :=
  fun z ↦ (ok z).cost

theorem flex_price (ok : FastTags B r u) : Actor.FlexPrice (fun z ↦ price (u z)) (flexCode B) :=
  fun z tags ↦ ⟨Nat.add_le_add (ok z tags).1 (by decide), (ok z tags).2.cost⟩

theorem raw_permits {Y : RawPolicy P bits m (States P bits m)}
    (pu : PolyBound u) (ok : Fast A q r u) (player : Y.player (rawCode A)) :
    RawPolicy.Allowed Y q (rawCode A) :=
  ⟨player,_,pu.add (PolyBound.const 9),raw_price A ok⟩

theorem flex_permits {Y : FlexPolicy P bits m q (States P bits m)}
    (pu : PolyBound u) (ok : FastTags B r u) (player : Y.player (flexCode B)) :
    FlexPolicy.Allowed Y (flexCode B) :=
  ⟨player,_,pu.add (PolyBound.const 9),flex_price B ok⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))

theorem raw_scope (ok : Fast A q r u) :
    Scope hh K e S f (fun z _ ↦ originals q (rawCode A) z) r := by
  intro z k pos
  refine ae_of_all _ fun x y ↦ ?_
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact (ok z).test D (f z) k pos (fun _ ↦ false) x y

theorem flex_scope (ok : FastTags B r u) :
    Scope hh K e S f (tagged (flexCode B)) r := by
  intro z k pos
  refine ae_of_all _ fun x y ↦ ?_
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact (ok z (Derived.tags x)).2.test D (f z) k pos (fun _ ↦ false) x y

end Meter

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
