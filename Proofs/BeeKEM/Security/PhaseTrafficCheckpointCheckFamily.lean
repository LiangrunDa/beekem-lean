module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

section One

variable {P : Suite} {Ω : Type} {n m q : Nat}
    {F : Feature m q 2} {early : User m → Bool} {A : Wide.Player P n m}
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem on_initial
    (ok : Follows F early none [] (A (.inl (.ready (D.initial ω.1))))) :
    Checked (r := 0) F (fun _ ↦ flag q (preMark early))
      (Public.visible ((D.derived f).game.run A k w ω)) := by
  apply Steps.checked (t := Public.visible ((D.derived f).game.run A k w ω)) _ (Timing.actual_derived D k ω w A f)
    (Learning.Replayed.derived D f A k w ω.1 ω.2)
    (Opening.chronology D f A k w ω) (ordered D f A k w ω)
  rw [D.derived_tree]
  obtain ⟨t,h,eq⟩ := Follows.replay (a := A (.inl (.ready (D.publicInputs ω.1).initial)))
    (D.publicInputs ω.1) (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) (Controller.schedule w ω.2)
    k (none,∅) 0 id ok
  rw [Public.Inputs.tree,eq]
  exact h

end One

open Learning.Joint (outputs)
open Filtered.Selective (Tiny)
open Phase.Auto (Cuts)
open Oracle.RandomBits (SameTraining)

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

variable {r : Nat} {F : Names.Batch.Flags m q}

def Policy (F : Names.Batch.Flags m q) (A : Derived.Actors P bits m q) (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∃ early : Fin (r+2) → User (m z) → Bool,
      ∀ tags initial, ∃ a,
        Follows (F z k) (early a) none [] (A z tags (.inl (.ready initial)))

theorem Policy.of_allowed {early : ∀ z : Nat, Nat → User (m z) → Bool}
    (ok : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ tags, Allowed (F z k) (early z k) (A z tags)) :
    Policy F A 0 :=
  fun z k hk top ↦ ⟨fun _ ↦ early z k,
    fun tags initial ↦ ⟨0,ok z k hk top tags initial⟩⟩

theorem Policy.of_verified
    {forms : ∀ z, Nat → Fin (r+2) → Pack.Syntax.Form (User (m z))}
    {early : ∀ z, Nat → Fin (r+2) → User (m z) → Bool}
    (verified : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a,
      verify (F z k) (early z k a) (forms z k a) = true)
    (uses : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ tags, ∃ a, (forms z k a).Allows (A z tags)) :
    Policy F A r := by
  intro z k hk top
  refine ⟨early z k,fun tags initial ↦ ?_⟩
  obtain ⟨a,allowed⟩ := uses z k hk top tags
  exact ⟨a,allowed_of_verify (verified z k hk top a) allowed initial⟩

open MeasureTheory
open Lottery.Retry (mean_const)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem Policy.sessions (ok : Policy F A r) :
    Sessions F hh K e S f A r := by
  intro z k hk top
  obtain ⟨early,ready⟩ := ok z k hk top
  refine ⟨fun a ↦ flag (q z) (preMark (early a)),ae_of_all _ ?_⟩
  intro x y D t _ i hit
  obtain ⟨a,branch⟩ := ready (Derived.tags x) (D.initial x)
  obtain ⟨_,good⟩ := on_initial (A := A z (Derived.tags x)) D (f z) k (fun _ ↦ false)
    (x,y) branch i hit
  exact ⟨a,good⟩

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
