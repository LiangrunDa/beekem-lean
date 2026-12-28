module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

open Reserve (big ids ids_len total le_big prefix_cost startPrice)

abbrev Memory (m : Nat) (P : Suite) (n : Nat) (σ : Type) :=
  Reserve.Begin (User m) P n (Stage (User m) P n σ)

abbrev Code (P : Suite) (m n : Nat) (σ : Type) := Actor (User m) (Packet (User m) P n) σ

abbrev Tagged (P : Suite) (m n q : Nat) (σ : Type) := (Slot q → P.PK) → Tick (Code P m n σ)

abbrev Players (P : Suite) (m n q : Nat) := (Slot q → P.PK) → Player (User m) P n

def select (T : Tagged P m n q σ) : Players P m n q := fun tags ↦ (T tags).value.player (q+1)

def Fits (T : Tagged P m n q σ) (u : Nat) :=
  ∀ tags, (T tags).steps ≤ u ∧ (T tags).value.Within (q+1) u

variable (p : Instant.Rule (User m)) (q : Nat) (C : Code P m n σ)

def outer : Actor.Code P m n (Memory m P n σ) :=
  Reserve.beginMachine (ids m) (machine p C (q+1))

theorem outer_code : (outer p q C).player (big m q+1) = replay p (C.player (q+1)) := by
  have len : big m q+1 = (ids m).length+2*(q+1) := by rw [ids_len,Reserve.total]
  rw [outer,len,Reserve.prefix_code,replay]
  exact congrArg (Reserve.preload _) (funext (player_code p C _))

def cost (m u : Nat) := startPrice (m+1) (price (m+1) u)

theorem cost_poly {m u : Nat → Nat} (pm : PolyBound m) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (m z) (u z)) :=
  Reserve.startPrice_poly (pm.add (PolyBound.const 1)) (price_poly (pm.add (PolyBound.const 1)) pu)

theorem outer_cost (old : C.Within (q+1) u) :
    (outer p q C).Within (big m q+1) (cost m u) := by
  have len : big m q+1 = (ids m).length+2*(q+1) := by rw [ids_len,Reserve.total]
  rw [outer,len,cost]
  conv => rhs; rw [← ids_len m]
  apply prefix_cost
  exact fun _ h ↦ priced old h

variable {q}

def tagged (T : Tagged P m n q σ) : Actor.Tagged P m n (big m q) (Memory m P n σ) :=
  fun tags ↦
    let a := T (tags ∘ Collect.slot (le_big m q))
    ⟨outer p q a.value,a.steps+8⟩

theorem tagged_code (T : Tagged P m n q σ) (tags : Slot (big m q) → P.PK) :
    Actor.select (tagged p T) tags = replay p (select T (tags ∘ Collect.slot (le_big m q))) :=
  outer_code _ _ _

theorem fits {T : Tagged P m n q σ} (old : Fits T u) :
    Actor.Fits (tagged p T) (cost m u) := by
  intro tags
  obtain ⟨lim,valid⟩ := old (tags ∘ Collect.slot (le_big m q))
  refine ⟨?_,outer_cost p q _ valid⟩
  simp only [tagged,cost,startPrice,price]
  omega

def convertedTags (T : Actor.Tagged P m n q σ) :
    Tagged P m n q (State (User m) P σ) := fun tags ↦
  ⟨receiver (T tags).value (q+1),(T tags).steps+8⟩

theorem converted_code (T : Actor.Tagged P m n q σ) (tags : Slot q → P.PK) :
    select (convertedTags T) tags = convert (Actor.select T tags) :=
  code (T tags).value (q+1)

theorem converted_fits {T : Actor.Tagged P m n q σ} (old : Actor.Fits T u) :
    Fits (convertedTags T) (Instant.price (q+1) u) := by
  intro tags
  obtain ⟨lim,valid⟩ := old tags
  refine ⟨?_,within valid⟩
  simp only [convertedTags,Instant.price]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
