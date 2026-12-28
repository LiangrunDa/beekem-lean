module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealMeter
public import Proofs.BeeKEM.Security.CommonCostAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

open Cost (Tick)
open Common.Route.Adaptive.Prefix
open Common.Compile (Source)

structure Program (P : Suite) (n m : Nat) where
  founder : User m
  step : Timed P n founder

def Program.design (C : Program P n m) : Design P n m := ⟨C.founder,C.step.erase⟩

namespace Program

variable {I : Type} {u : Nat} (config : I → Tick (Program P n m))

def Fits (q u : Nat) := ∀ t, (config t).steps ≤ u ∧ (config t).value.step.Fits q u

def kit (q : Nat) : Auto.Meter.Kit P (n+1) m q 1 (Trace P n m) I where
  mark t a := ⟨Span.others (config t).value.founder a, (config t).steps + 4⟩
  load t := ⟨(config t).value.step.watch, (config t).steps + 2⟩
  menu := catalogue m n q
  source z := CommonRound.source z.win.founder z.win.early z.win.more q

def price (m q u : Nat) := Timed.price m q u + Source.cache m q 20

theorem poly {m q u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (u z)) :=
  (Timed.poly pm pq pu).add (Source.cache_poly pm pq (PolyBound.const 20))

theorem within (ok : Fits config q u) :
    (kit config q).Within (price m q u) := by
  have le : Timed.price m q u ≤ price m q u := Nat.le_add_right _ _
  refine ⟨fun t b ↦ ?_,fun t ↦ ?_,fun t ↦ ?_,fun z r ↦ ?_⟩
  · have h := (ok t).1
    change (config t).steps + 4 ≤ _
    apply le_trans _ le
    unfold Timed.price
    omega
  · have h := (ok t).1
    change (config t).steps + 2 ≤ _
    apply le_trans _ le
    unfold Timed.price
    omega
  · have seen := (config t).value.step.within (ok t).2
    exact ⟨fun a ↦ (seen.start a).trans le,
      fun i z path lt r ↦ (seen.stop i z path lt r).trans le,
      fun i z path lt r active y ↦ (seen.step i z path lt r active y).trans le⟩
  · exact (source_within z.win.founder z.win.early z.win.more q r).trans (Nat.le_add_left _ _)

theorem look (t : I) :
    (kit config q).look t = (config t).value.design.plan.observe := rfl

theorem initial (t : I) :
    (kit config q).initial t = Span.others (config t).value.founder := rfl

end Program

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
