module

public import Proofs.BeeKEM.Security.SelectLevelsReserveStartPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Collect (Bag learn cached charge)

abbrev Memory (m : Nat) (P : Suite) (n : Nat) (σ : Type) :=
  Begin (User m) P n (Redact.Memory (User m) P n
    (Collect.State (User m) P (Observe.State (User m) × σ)))

def big (m q : Nat) := (m+1)+(2*q+1)

theorem total (m q : Nat) : big m q+1 = (m+1)+2*(q+1) := by unfold big; omega

theorem le_big (m q : Nat) : q ≤ big m q := by unfold big; omega

def bound (m q : Nat) := big m q+1

def cost (m q u : Nat) :=
  startPrice (m+1) (Redact.price (bound m q) (price (bound m q)
    (EndFilter.price (q+1) u (fee m (q+1)))))

theorem big_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ big (m z) (q z)) :=
  (pm.add (PolyBound.const 1)).add (((PolyBound.const 2).mul pq).add (PolyBound.const 1))

theorem cost_poly {m q u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (m z) (q z) (u z)) :=
  let pb := (big_poly pm pq).add (PolyBound.const 1)
  let ps := pq.add (PolyBound.const 1)
  startPrice_poly (pm.add (PolyBound.const 1)) (Redact.price_poly pb
    (price_poly pb (EndFilter.price_poly ps pu (fee_poly pm ps))))

variable (fill : P.SK) (d : Plan m q) (k : Nat) (i : Slot q)
    (C : Actor (User m) (Response (User m) P n) σ)

def mainMachine (l : Bag P) :=
  Redact.machine fill k (machine fill (values d) k
    (EndFilter.machine (test (values d) k i.val) C) (q+1) l)

theorem body_code (l : Bag P) : (mainMachine fill d k i C l).player (2*(q+1)) =
    body fill k (values d) i.val l (C.player (q+1)) := by
  unfold mainMachine body
  rw [Redact.code,realizes _ _ _ _ _ _ _ le_rfl,EndFilter.realizes]

def outer (A : Veil.Player (User m) P n) :=
  preload (ids m) (fun l ↦ body fill k (values d) i.val l A)

def outerMachine : Actor (User m) (Response (User m) P n) (Memory m P n σ) :=
  beginMachine (ids m) (mainMachine fill d k i C)

theorem outer_code : (outerMachine fill d k i C).player (big m q+1) =
    outer fill d k i (C.player (q+1)) := by
  have len : big m q+1 = (ids m).length + 2*(q+1) := by rw [ids_len,total]
  rw [outerMachine,len,prefix_code]
  exact congrArg (preload (ids m)) (funext (body_code fill d k i C))

variable {fill d k i C}

theorem outer_cost (orig : C.Within (q+1) u) (win : k ≤ q+2) :
    (outerMachine fill d k i C).Within (big m q+1) (cost m q u) := by
  have len : big m q+1 = (ids m).length + 2*(q+1) := by rw [ids_len,total]
  have cap : k ≤ bound m q := by unfold bound big; omega
  rw [outerMachine,len,cost]
  conv => rhs; rw [← ids_len]
  apply prefix_cost
  intro l room
  rw [ids_len] at room
  exact Redact.within (within_cost (EndFilter.within orig (priced _ _ _ _))
    (by unfold bound; rw [total]; omega) cap) cap

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
