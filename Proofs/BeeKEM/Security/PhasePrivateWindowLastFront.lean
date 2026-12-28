module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastAccept

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ τ : Nat → Type}

open Agreement.Observe.Windows (latest latest_safe)
open Agreement.Observe.Windows.Only (policy player)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune
open Learning.BatchFit.Prune.Filtered.VCD.Input

variable {M n : Nat} {P : Suite} {Ω : Type}

def front (k : Nat) (t : Transcript (User M)) : Transcript (User M) :=
  let xs := latest k t.log
  ⟨Agreement.replay xs,xs,(Cost.check t.dag k t.log).value && t.guess,false⟩

theorem front_safe (k : Nat) (t : Transcript (User M)) :
    BeePred (front k t).dag k (front k t).log := latest_safe _ _

theorem front_eq (D : Data (User M) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n M) (a : Nat) :
    let t := (D.derived f).game.run A k w ω
    let v := (D.derived f).game.run (Agreement.Observe.Windows.Only.player a A) k w ω
    Public.visible v = front a (Public.visible t) := by
  intro t v
  obtain ⟨log,dag,same⟩ := Agreement.Observe.Windows.Only.run D f k ω w A a
  have safe : BeePred v.dag a v.log := by
    rw [dag,log]
    exact latest_safe _ _
  have guess : v.guess = ((Cost.check t.dag a t.log).value && t.guess) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,Cost.check_iff]
    exact (and_iff_right safe).symm.trans same
  change Transcript.mk v.dag v.log v.guess false =
    Transcript.mk (Agreement.replay (latest a t.log)) (latest a t.log)
      ((Cost.check t.dag a t.log).value && t.guess) false
  rw [dag,log,guess]

def restrictPlayer {M Q n : Nat} {P : Suite} (a : Nat) (A : Derived.Tagged P n M Q) :
    Derived.Tagged P n M Q :=
  fun tag ↦ Agreement.Observe.Windows.Only.player a (A tag)

theorem single {Q H : Nat} (G : Data (User M) (Draw P M Q H) P n)
    (f : Transform (Draw P M Q H) n) (A : Derived.Tagged P n M Q)
    (k : Nat) (x : Coins (Draw P M Q H) (Bits n)) :
    Learning.Joint.run k G f (restrictPlayer k A) x false =
      front k (Learning.Joint.run k G f A x false) :=
  front_eq G f k x (fun _ ↦ false) (A (Derived.tags x.1)) k

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last
