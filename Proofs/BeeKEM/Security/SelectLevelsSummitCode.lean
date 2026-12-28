module

public import Proofs.BeeKEM.Security.SelectLevelsSummitRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

abbrev Memory (U σ : Type) :=
  Live.Monitor.Policy.State (Syntax.State U) (Observe.State U × σ)

def machine (c : Nat) (C : Actor U Y σ) (d : Nat) : Actor U Y (Memory U σ) :=
  (guard c).code false (EndFilter.machine (test c) C) d

theorem realizes (c : Nat) (C : Actor U Y σ) (d : Nat) :
    (machine c C d).player d = part c (C.player d) := by
  rw [machine,Live.Monitor.Policy.realizes,EndFilter.realizes]
  rfl

def price (d u : Nat) :=
  let v := EndFilter.price d u (Cost.scanBound d 6 + 3)
  v+v+21+7

theorem price_poly {d u : Nat → Nat} (pd : PolyBound d) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (d z) (u z)) := by
  have pv := EndFilter.price_poly pd pu
    ((Cost.scan_poly pd (PolyBound.const 6)).add (PolyBound.const 3))
  exact ((pv.add pv).add (PolyBound.const 21)).add (PolyBound.const 7)

theorem within (c : Nat) {C : Actor U Y σ} (ok : C.Within d u) :
    (machine c C d).Within d (price d u) :=
  (cheap c d).code false (EndFilter.within ok (priced c d))

def tagged (c : Nat) (T : Actor.Tagged P m n q σ) :
    Actor.Tagged P m n q (Memory (User m) σ) :=
  fun ids ↦ ⟨machine c (T ids).value (q+1),(T ids).steps+6⟩

theorem select (c : Nat) (T : Actor.Tagged P m n q σ) :
    Actor.select (tagged c T) = fun ids ↦ part c (Actor.select T ids) :=
  funext fun ids ↦ realizes c (T ids).value (q+1)

theorem fits (c : Nat) {T : Actor.Tagged P m n q σ} (ok : Actor.Fits T u) :
    Actor.Fits (tagged c T) (price (q+1) u) := by
  intro ids
  obtain ⟨paid,old⟩ := ok ids
  refine ⟨?_,within c old⟩
  change (T ids).steps+6 ≤ _
  simp only [price,EndFilter.price]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
