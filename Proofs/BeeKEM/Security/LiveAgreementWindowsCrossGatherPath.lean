module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherInspect
public import Proofs.BeeKEM.Security.CommonPackFeatureClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide Wide.Select Wide.Select.Timing
open Phase.Learning (Ground Replayed)
open Phase.Learning.HeldOut (Trace)
open Phase.Traffic.ScanRows.Intervals.Breaks (Truth)
open Phase.Private.Window

variable {a x : User m} {xs : List (User m)} {s : View} {t u : Trace m}

open Wide.Select.Common.Pack
open Phase.Traffic.Checkpoints.Check.Paths (Path)

theorem History.room (h : History a xs r t) (lim : t.log.length ≤ q+1) :
    lastIndex xs ≤ q+1 := by
  have last : Source a xs a (lastIndex xs) := Or.inr ⟨rfl,rfl⟩
  have num := Feature.Recovery.serial_bound h.replayed.serial (h.start.subset last.received.1)
  change lastIndex xs < 1 + t.log.length at num
  omega

structure Roster (m : Nat) where
  founder : User m
  guests : List (User m)
  valid : (founder :: guests).Nodup

variable {L : Nat} {C : Fin L → Roster m} {A : Wide.Player P n m}

def Follows (C : Fin L → Roster m) (A : Wide.Player P n m) : Prop :=
  ∀ init rs b, Path (A (.inl (.ready init))) rs b →
    ∃ i r, rs = requests (C i).founder (C i).guests r

namespace Follows

variable (ok : Follows C A) (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
  (w : Nat → Bool) (ω : Coins Ω (Bits n))
include ok

theorem reached :
    let t := (D.derived f).game.run A k w ω
    ∃ i r, History (C i).founder (C i).guests r (Public.visible t) := by
  intro t
  obtain ⟨i,r,eq⟩ := ok _ _ _ (Script.Requests.reached D f k ω w A)
  let a := (C i).founder
  let xs := (C i).guests
  let guess : Round.Judge (User m) P n := fun _ ↦ t.guess
  let B := Growing.play (requests a xs r) guess
  have observed := Observe.observes D f k ω w A
  dsimp only at observed
  rw [eq] at observed
  have line := Script.Requests.from_line D f k ω w guess (requests a xs r)
  obtain ⟨_,_,run,_⟩ := full_run (D.publicInputs ω.1) k r (C i).valid
  have answered : ((D.derived f).game.run B k w ω).guess = t.guess := by
    have answer := congrArg Transcript.guess (run.derived ω.2 w D f ω.1 guess)
    exact answer
  have same : Public.visible t = Public.visible ((D.derived f).game.run B k w ω) :=
    Public.visible_eq ⟨observed.2.symm.trans line.2,observed.1.symm.trans line.1,answered.symm⟩ rfl
  exact ⟨i,r,same.symm ▸ history D f k r w ω guess (C i).valid⟩

theorem front (queries : Game.QueryBound A (q+1)) (window : Nat) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    ∃ i, Canonical (C i).founder (C i).guests q window (Last.front window t) := by
  intro t
  obtain ⟨i,r,h⟩ := ok.reached D f k w ω
  have bound : t.log.length ≤ q+1 := queries.length _ _ _ _
  have room := h.room bound
  have re : Replayed (Last.front window t) := by
    unfold t
    rw [← Last.front_eq D f k ω w A window]
    exact Replayed.derived D f _ k w ω.1 ω.2
  have low := h.untouched window
  have high : (Last.front window t).log <+: t.log := latest_pre window t.log
  have real : RealLog (Last.front window t).dag (Last.front window t).log :=
    Cross.actual D f k ω w A window
  exact ⟨i,room,low,re,h.single low high re room,
    Cross.Checked.clear (fun _ hit ↦ (h.handoff low high hit).rule real.toEntryLog)
      real.toEntryLog (Last.front_safe window t)⟩

end Follows

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
