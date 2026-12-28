module

public import Proofs.BeeKEM.Security.SelectLevelsFilterDiff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

open Reserve (Memory big startPrice le_big ids ids_len beginMachine prefix_code prefix_cost)
open Collect (Bag)

noncomputable def cost (m q L u : Nat) :=
  startPrice (m+1) (Redact.price (Reserve.bound m q) (Reserve.price (Reserve.bound m q)
    (EndFilter.price (q+1) u (fee m q L))))

theorem cost_poly {m q L u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (m z) (q z) (L z) (u z)) :=
  let pb := (Reserve.big_poly pm pq).add (PolyBound.const 1)
  let ps := pq.add (PolyBound.const 1)
  Reserve.startPrice_poly (pm.add (PolyBound.const 1)) (Redact.price_poly pb
    (Reserve.price_poly pb (EndFilter.price_poly ps pu (fee_poly pm pq pL))))

variable {L : Nat} (fill : P.SK) (k : Nat) (i : Slot q) (a : Fin (count q L))
    (C : Actor (User m) (Response (User m) P n) σ)

noncomputable def mainMachine (l : Bag P) :=
  Redact.machine fill k (Reserve.machine fill (rule m i a) k
    (EndFilter.machine (test i k a) C) (q+1) l)

theorem body_code (l : Bag P) : (mainMachine fill k i a C l).player (2*(q+1)) =
    body fill k i a l (C.player (q+1)) := by
  unfold mainMachine body part
  rw [Redact.code,Reserve.realizes _ _ _ _ _ _ _ le_rfl,EndFilter.realizes]

noncomputable def outerMachine : Actor (User m) (Response (User m) P n) (Memory m P n σ) :=
  beginMachine (ids m) (mainMachine fill k i a C)

theorem outer_code : (outerMachine fill k i a C).player (big m q+1) =
    outer fill k i a (C.player (q+1)) := by
  have len : big m q+1 = (ids m).length + 2*(q+1) := by rw [ids_len,Reserve.total]
  rw [outerMachine,len,prefix_code]
  exact congrArg (Reserve.preload (ids m)) (funext (body_code fill k i a C))

variable {fill a k i C} in
theorem outer_cost (orig : C.Within (q+1) u) (win : k ≤ q+2) :
    (outerMachine fill k i a C).Within (big m q+1) (cost m q L u) := by
  have len : big m q+1 = (ids m).length + 2*(q+1) := by rw [ids_len,Reserve.total]
  have cap : k ≤ Reserve.bound m q := by unfold Reserve.bound big; omega
  rw [outerMachine,len,cost]
  conv => rhs; rw [← ids_len]
  apply prefix_cost
  intro l room
  rw [ids_len] at room
  exact Redact.within (Reserve.within_cost (EndFilter.within orig (priced _ _ _))
    (by unfold Reserve.bound; rw [Reserve.total]; omega) cap) cap

noncomputable def tagged (T : Actor.Tagged P m n q σ) : Actor.Tagged P m n (big m q) (Memory m P n σ) :=
  fun tags ↦
    let b := T (tags ∘ Collect.slot (le_big m q))
    ⟨outerMachine fill k i a b.value,b.steps+Reserve.bound m q+8⟩

theorem select (T : Actor.Tagged P m n q σ) (tags : Slot (big m q) → P.PK) :
    Actor.select (tagged fill k i a T) tags =
      outer fill k i a (Actor.select T (tags ∘ Collect.slot (le_big m q))) :=
  outer_code _ _ _ _ _

variable {fill a k i} in
theorem fits {T : Actor.Tagged P m n q σ} (orig : Actor.Fits T u)
    (win : k ≤ q+2) : Actor.Fits (tagged fill k i a T) (cost m q L u) := by
  intro tags
  obtain ⟨s,t⟩ := orig (tags ∘ Collect.slot (le_big m q))
  refine ⟨?_,outer_cost t win⟩
  change (T (tags ∘ Collect.slot (le_big m q))).steps+Reserve.bound m q+8 ≤ _
  unfold cost startPrice Redact.price Reserve.price EndFilter.price
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
