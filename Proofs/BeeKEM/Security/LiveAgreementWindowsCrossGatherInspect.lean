module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherFront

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

open Phase.Learning
open Wide.Select.Common.Pack
open Script.Requests

structure Canonical (a : User m) (xs : List (User m)) (q k : Nat) (u : Trace m) : Prop where
  room : lastIndex xs ≤ q+1
  seen : startLog a xs <+: u.log
  replayed : Replayed u
  single : maxima q u = {index room}
  clear : Common.clear q (Common.all m) k u = true

theorem canonical (D : Data (User m) Ω P n) (f : Transform Ω n) (k r : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) (guess : Round.Judge (User m) P n)
    (good : (a :: xs).Nodup) (room : lastIndex xs ≤ q+1) (window : Nat) :
    Canonical a xs q window (Last.front window (Public.visible
      ((D.derived f).game.run (Growing.play (requests a xs r) guess) k w ω))) := by
  let A := Growing.play (requests a xs r) guess
  let t := Public.visible ((D.derived f).game.run A k w ω)
  let u := Last.front window t
  have h : History a xs r t := history D f k r w ω guess good
  have replay : Replayed u := by
    unfold u t
    rw [← Last.front_eq D f k ω w A window]
    exact Replayed.derived D f _ k w ω.1 ω.2
  have low : startLog a xs <+: u.log := h.untouched window
  have high : u.log <+: t.log := latest_pre window t.log
  have real : RealLog u.dag u.log := Cross.actual D f k ω w A window
  exact ⟨room,low,replay,h.single low high replay room,
    Cross.Checked.clear (fun _ hit ↦ (h.handoff low high hit).rule real.toEntryLog)
      real.toEntryLog (Last.front_safe window t)⟩

theorem Canonical.word (ok : Canonical a xs q k u) {b : Wide.Slot q} (hit : b ∈ maxima q u) :
    Journal.word b u = Journal.key (throughRow b (startLog a xs)) := by
  rw [ok.single,Finset.mem_singleton] at hit
  subst b
  have row : Source a xs a ((index ok.room).val+1) := Or.inr ⟨rfl,index_eq ok.room⟩
  exact (word_of_prefix (t := entry (startLog a xs)) (v := u)
    (History.target (u := entry (startLog a xs)) (List.prefix_refl _) row)
    (ok.seen.filter _)).symm

theorem line (good : (a :: xs).Nodup) (room : lastIndex xs ≤ q+1) (k : Nat)
    (mem : u ∈ (Syntax.line (requests a xs r)).records none) :
    Canonical a xs q k (Last.front k u) := by
  let ω : Coins Unit (Bits 0) := ((),fun _ _ ↦ false)
  let w := fun _ : Nat ↦ false
  have eq := Syntax.line_derived (model m) Data.unchanged k ω.1 ω.2 w mem
  exact eq ▸ canonical (model m) Data.unchanged k r w ω (fun _ ↦ u.guess) good room k

theorem start_eq (good : (a :: xs).Nodup) :
    (Observe.run Observe.start (start a xs)).value.log = startLog a xs := by
  let D := model m
  let ω : Coins Unit (Bits 0) := ((),fun _ _ ↦ false)
  let w := fun _ : Nat ↦ false
  let guess : Round.Judge (User m) Syntax.UnitSuite 0 := fun _ ↦ true
  obtain ⟨_,_,ok,_⟩ := Gather.run (D.publicInputs ω.1) 0 good
  exact (from_line D Data.unchanged 0 ω w guess _).1.trans
    (congrArg Transcript.log (ok.derived ω.2 w D Data.unchanged ω.1 guess))

variable {L : Nat}

def schedule (a : Fin L → User m) (xs : Fin L → List (User m)) : Schedule m L :=
  fun i ↦ start (a i) (xs i)

theorem verified {B : Nat} (a : Fin L → User m) (xs : Fin L → List (User m))
    (pick : Fin B → Fin L) (turns : Fin B → Nat)
    (good : ∀ i, (a i :: xs i).Nodup) (room : ∀ i, lastIndex (xs i) ≤ q+1) (k : Nat) :
    Script.Requests.inspect (schedule a xs) q 1 k
      (Syntax.lines fun j ↦ requests (a (pick j)) (xs (pick j)) (turns j)) = true := by
  apply inspect_iff.mpr
  intro v mem
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp mem
  have ok := line (r := turns j) (u := v) (good (pick j)) (room (pick j)) k hit
  refine ⟨⟨by rw [ok.single,Finset.card_singleton],pick j,?_⟩,ok.clear⟩
  intro i active
  have eq : catalog (schedule a xs) (pick j) = startLog (a (pick j)) (xs (pick j)) :=
    start_eq (good (pick j))
  rw [eq]
  exact ok.word active

theorem all_windows {B : Nat} (a : Fin L → User m) (xs : Fin L → List (User m))
    (pick : Fin B → Fin L) (turns : Fin B → Nat)
    (good : ∀ i, (a i :: xs i).Nodup) (room : ∀ i, lastIndex (xs i) ≤ q+1) :
    inspectAll (schedule a xs) q 1
      (Syntax.lines fun j ↦ requests (a (pick j)) (xs (pick j)) (turns j)) = true :=
  inspectAll_iff.mpr fun k _ _ ↦ verified a xs pick turns good room k

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
