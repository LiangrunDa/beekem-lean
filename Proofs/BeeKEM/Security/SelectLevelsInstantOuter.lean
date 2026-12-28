module

public import Proofs.BeeKEM.Security.SelectLevelsInstantCost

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

open Reserve (ids big ids_len)
open Collect (Bag)

abbrev Memory (m : Nat) (P : Suite) (n : Nat) (σ : Type) :=
  let X := User m
  let Y := Redact.Memory X P n (Collect.State X P (Observe.State X × σ))
  Reserve.Begin X P n (State X P (Redact.Memory X P n (Observe.State X × Y)))

variable {α : Type} [Policy (User m) α] (fill : P.SK) (d : α) (k : Nat)
    (F : EndFilter.Test (User m)) (q : Nat)

def base (l : Bag P) (A : Veil.Player (User m) P n) :=
  Redact.overlay fill k (Veil.limit (Narrow.top _ k)
    (Reserve.collect d fill l (EndFilter.wrap F A)))

def regular (A : Veil.Player (User m) P n) :=
  Reserve.preload (ids m) (fun l ↦ base fill d k F l A)

def player (A : Veil.Player (User m) P n) :=
  preface fill (flags d) (fun l ↦ base fill d k F l A)

theorem fixed (A : Veil.Player (User m) P n) : Strict (flags d) (player fill d k F A) :=
  strict fill (fun l ↦ supply fill d k l (EndFilter.wrap F A))

variable (C : Actor (User m) (Response (User m) P n) σ)

def main (l : Bag P) :=
  Redact.machine fill k (Reserve.machine fill d k (EndFilter.machine F C) (q+1) l)

theorem body_code (l : Bag P) :
    (main fill d k F q C l).player (2*(q+1)) =
      base fill d k F l (C.player (q+1)) := by
  unfold main base
  rw [Redact.code,Reserve.realizes _ _ _ _ _ _ _ le_rfl,EndFilter.realizes]

def outer : Actor (User m) (Response (User m) P n) (Memory m P n σ) :=
  Reserve.beginMachine (ids m)
    (fun l ↦ compiled (flags d) (main fill d k F q C l) fill (2*(q+1)))

theorem outer_code : (outer fill d k F q C).player (big m q+1) =
    player fill d k F (C.player (q+1)) := by
  have len : big m q+1 = (ids m).length+2*(q+1) := by rw [ids_len,Reserve.total]
  rw [outer,len,Reserve.prefix_code,player,preface]
  apply congrArg (Reserve.preload _)
  funext l
  rw [code,body_code]

def cost (m q u v : Nat) :=
  Reserve.startPrice (m+1) (fee (2*(q+1))
    (Redact.price (Reserve.bound m q) (Reserve.price (Reserve.bound m q)
      (EndFilter.price (q+1) u v))))

theorem cost_poly {m q u v : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (fun z ↦ cost (m z) (q z) (u z) (v z)) :=
  let pb := (Reserve.big_poly pm pq).add (PolyBound.const 1)
  let ps := pq.add (PolyBound.const 1)
  Reserve.startPrice_poly (pm.add (PolyBound.const 1))
    (fee_poly ((PolyBound.const 2).mul ps) (Redact.price_poly pb
      (Reserve.price_poly pb (EndFilter.price_poly ps pu pv))))

variable {C q F k fill d}

theorem outer_cost (old : C.Within (q+1) u) (win : k ≤ q+2) (paid : EndFilter.priced F (q+1) v) :
    (outer fill d k F q C).Within (big m q+1) (cost m q u v) := by
  have len : big m q+1 = (ids m).length+2*(q+1) := by rw [ids_len,Reserve.total]
  have cap : k ≤ Reserve.bound m q := by unfold Reserve.bound big; omega
  rw [outer,len,cost]
  conv => rhs; rw [← ids_len]
  apply Reserve.prefix_cost
  intro l room
  rw [ids_len] at room
  exact compiled_cost (Redact.within (Reserve.within_cost (EndFilter.within old paid)
    (by unfold Reserve.bound; rw [Reserve.total]; omega) cap) cap)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
