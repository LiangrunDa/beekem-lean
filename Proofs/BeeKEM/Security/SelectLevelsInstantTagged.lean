module

public import Proofs.BeeKEM.Security.SelectLevelsInstantOuter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Reserve (Policy skip)

open Reserve (big le_big)

variable {α : Type} [Policy (User m) α] (fill : P.SK) (d : α) (k : Nat)
    (F : EndFilter.Test (User m))

def tagged (T : Actor.Tagged P m n q σ) : Actor.Tagged P m n (big m q) (Memory m P n σ) :=
  fun tags ↦
    let b := T (tags ∘ Collect.slot (le_big m q))
    ⟨outer fill d k F q b.value,b.steps+Reserve.bound m q+8⟩

theorem select (T : Actor.Tagged P m n q σ) (tags : Slot (big m q) → P.PK) :
    Actor.select (tagged fill d k F T) tags =
      player fill d k F (Actor.select T (tags ∘ Collect.slot (le_big m q))) :=
  outer_code _ _ _ _ _ _

variable {fill d k F} in
theorem fits {T : Actor.Tagged P m n q σ} (old : Actor.Fits T u)
    (win : k ≤ q+2) (paid : EndFilter.priced F (q+1) v) :
    Actor.Fits (tagged fill d k F T) (cost m q u v) := by
  intro tags
  obtain ⟨s,t⟩ := old (tags ∘ Collect.slot (le_big m q))
  refine ⟨?_,outer_cost t win paid⟩
  change (T (tags ∘ Collect.slot (le_big m q))).steps+Reserve.bound m q+8 ≤ _
  unfold cost Reserve.startPrice fee price Redact.price Reserve.price EndFilter.price
  omega

theorem event (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player (User m) P n) (b : Bool) :
    D.derivedEvent f (fun x ↦ player fill d k F (B x)) 1 b =
      D.derivedEvent f (fun x ↦ regular fill d k F (B x)) 1 b := by
  ext ω
  exact preface_iff fill f ω (fun _ ↦ b) D (fun l ↦ supply fill d k l (EndFilter.wrap F (B ω.1)))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) {Q : Nat}

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m Q) :
    Derived.rate hh K e enc decode S (fun tags ↦ player fill d k F (A tags)) 1 =
      Derived.rate hh K e enc decode S (fun tags ↦ regular fill d k F (A tags)) 1 := by
  funext b
  exact congrArg (Measure.real (law (draws S m Q h) (uniform n)))
    (event fill d k F (generate m Q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) b)

theorem raw_rate (A : Veil.Player (User m) P n) :
    Plain.rate (q := Q) hh K e S (player fill d k F A) 1 =
      Plain.rate (q := Q) hh K e S (regular fill d k F A) 1 := by
  funext b
  have eq := event fill d k F (generate m Q h hh K e) Data.unchanged (fun _ ↦ A) b
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m Q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
