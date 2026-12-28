module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealCost
public import Proofs.BeeKEM.Security.LiveBroadcastRevealFamily
public import Proofs.BeeKEM.Security.CommonCostAutoSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Coded

open IdealSecret Wide Wide.Select
open Cost (Tick)
open Common.Route (Tags)
open Meter.Actor (Original DerivedCode originals tagged RawPrice FlexPrice)
open Lottery (RawPolicy FlexPolicy)
open OpeningReads.Family (BitsN)

abbrev Raw (P : Nat → Suite) (n m : Nat → Nat) := ∀ z, Program (P z) (n z) (m z)
abbrev Tagged (P : Nat → Suite) (n m q : Nat → Nat) :=
  ∀ z, Tags (P z) (q z) → Tick (Program (P z) (n z) (m z))
abbrev States (P : Nat → Suite) (n m : Nat → Nat) :=
  fun z ↦ Driver.State (P z) (m z) (n z)

variable {P : Nat → Suite} {n m q u : Nat → Nat} (A : Raw P n m) (D : Tagged P n m q)

def plainCode : Original P (BitsN n) m (States P n m) :=
  fun z ↦ Driver.actor (A z)

def taggedCode : DerivedCode P (BitsN n) m q (States P n m) :=
  fun z t ↦ ⟨Driver.actor (D z t).value,(D z t).steps+1⟩

def Fits (q u : Nat → Nat) : Prop := ∀ z, (A z).step.Fits (q z) (u z)

def FitsTags (u : Nat → Nat) : Prop := ∀ z, Program.Fits (D z) (q z) (u z)

def plainInputs (z : Nat) (_ : Unit) : Tick (Program (P z) (n z) (m z)) := ⟨A z,1⟩

theorem plain_fits (ok : Fits A q u) (z : Nat) :
    Program.Fits (plainInputs A z) (q z) (u z+1) := by
  intro _
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), (ok z).queries,
    fun pk xs h ↦ ((ok z).cost pk xs h).trans (Nat.le_succ _)⟩

theorem raw_player (ok : Fits A q u) (z : Nat) :
    originals q (plainCode A) z = (A z).design.plan.player :=
  Driver.compiled (A z) (ok z).queries

theorem flex_player (ok : FitsTags D u) (z : Nat) (t : Tags (P z) (q z)) :
    tagged (taggedCode D) z t = (D z t).value.design.plan.player :=
  Driver.compiled _ (ok z t).2.queries

theorem raw_price (ok : Fits A q u) :
    RawPrice q (fun z ↦ Driver.charge (q z) (u z)) (plainCode A) :=
  fun z ↦ Driver.within (A z) (ok z)

theorem flex_price (ok : FitsTags D u) :
    FlexPrice (fun z ↦ Driver.charge (q z) (u z)) (taggedCode D) := by
  intro z t
  refine ⟨?_, Driver.within _ (ok z t).2⟩
  change (D z t).steps+1 ≤ Driver.charge (q z) (u z)
  have := (ok z t).1
  unfold Driver.charge
  omega

theorem raw_permits (pq : PolyBound q) (pu : PolyBound u) (ok : Fits A q u)
    {Y : RawPolicy P (BitsN n) m (States P n m)} (actor : Y.player (plainCode A)) :
    RawPolicy.Allowed Y q (plainCode A) :=
  ⟨actor,_,Driver.charge_poly pq pu,raw_price A ok⟩

theorem flex_permits (pq : PolyBound q) (pu : PolyBound u) (ok : FitsTags D u)
    {Y : FlexPolicy P (BitsN n) m q (States P n m)} (actor : Y.player (taggedCode D)) :
    FlexPolicy.Allowed Y (taggedCode D) :=
  ⟨actor,_,Driver.charge_poly pq pu,flex_price D ok⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Coded
