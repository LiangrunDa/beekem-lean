module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryZero
public import Proofs.BeeKEM.Security.PhasePrivateBinaryCounts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Zero

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

open Window.Extra (join unpack width)
open Training.Panel
open Training.Meter (Bounded records)
open Learning.Meter (TraceCode)
open Cost (Tick ViewBound)
open HeldOut (Trace)

variable {w t : Nat → Nat}

section Trace

variable {M : Nat}

def clear (k : Nat) (v : Trace M) : Trace M :=
  if (Cost.check v.dag k v.log).value then v else Training.Paired.silent M

def keep (k : Nat) (v : Trace M) : Trace M := select (clear k v)

theorem accepted (k : Nat) {v : Trace M} (hit : Game.Accept k true v) : keep k v = v := by
  simp [keep,clear,Cost.check_iff,hit.1,select,hit.2]

theorem rejected (k : Nat) {v : Trace M} (no : ¬Game.Accept k true v) :
    keep k v = Training.Paired.silent M := by
  by_cases ok : BeePred v.dag k v.log
  · have bad : v.guess ≠ true := fun e ↦ no ⟨ok,e⟩
    simp [keep,clear,Cost.check_iff,ok,select,bad]
  simp [keep,clear,Cost.check_iff,ok,select,Training.Paired.silent]

theorem accepts_zero (k : Nat) {v : Trace M} (hit : Game.Accept k false v) :
    keep k (answer false v) = answer false v := accepted k ((accept k v).mpr hit)

theorem omits_other (k : Nat) {v : Trace M} (no : ¬Game.Accept k false v) :
    keep k (answer false v) = Training.Paired.silent M :=
  rejected k ((accept k v).not.mpr no)

end Trace

def checked (Y : Ordinary.Pairs bits m q w) : Ordinary.Pairs bits m q w :=
  fun z a j b ↦ clear a (Y z a j b)

def audit {Y : Ordinary.Pairs bits m q w} (V : TraceCode (records Y)) :
    TraceCode (records (checked Y)) where
  draw z a u s :=
    let v := V.draw z a u s
    let ok := Cost.check v.value.dag a v.value.log
    ⟨if ok.value then v.value else Training.Paired.silent (m z), v.steps + ok.steps + 3⟩
  correct z a u s := congrArg (clear a) (V.correct z a u s)

theorem bounded {Y : Nat → Ordinary.Pairs bits m q w}
    {V : ∀ j, TraceCode (records (Y j))} (pq : PolyBound q) (ready : Bounded V) :
    Bounded (fun j ↦ audit (V j)) := by
  obtain ⟨p,pp,cost⟩ := ready
  have add := pq.add (PolyBound.const 1)
  refine ⟨_,(pp.add (Cost.check_poly add add)).add (PolyBound.const 3),fun j z k hk d s ↦ ?_⟩
  obtain ⟨time,len,view⟩ := cost j z k hk d s
  have eq : ((V j).draw z k d s).value = Training.logs (Y j) z k s := (V j).correct z k d s
  refine ⟨?_,?_⟩
  · simp only [audit,eq]
    exact Nat.add_le_add_right (Nat.add_le_add time (Cost.check_steps len view)) 3
  simp only [Training.logs,checked,clear]
  split
  · exact ⟨len,view⟩
  simp [Training.Paired.silent,ViewBound]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q)

def flipped (X : Nat → Derived.Actors P bits m q) : Training.Panel.Players P bits m q :=
  fun _ j z t ↦ vote false (X j z t)

def observe (z k j : Nat) :=
  (keep k ∘ answer false) ∘ Contact.record (protocol S hh m q z) (f z) (X j z) k

theorem same (a j z : Nat) (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool) :
    Joint.run a (protocol S hh m q z) (f z) (flipped X a j z) ω b =
      answer false (Joint.run a (protocol S hh m q z) (f z) (X j z) ω b) := by
  simp only [Joint.run,flipped,run_vote]
  rfl

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Zero
