module

public import Proofs.BeeKEM.PPT.Frontier.NoticePoint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Listing)

variable {P : Suite} {m n q h : Nat} {I : Type}
    (f : (Wide.Slot q → P.PK) → I)
    (hh : 0 < h) (k : Nat) (i : Wide.Slot q) (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)
    {L : Nat} (G : I → Listing m q L) (K : Keys P) (e : P.SK ↪ Bits n)
    (F : Transform (Draw P m q h) n)

theorem difference (lim : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (sound : ∀ d, (G d).Sound k i)
    (C : I → Transcript (User m) → Prop)
    (ok : ∀ d t, Levels.Replay.RealLog q hh k t → Screen.Accept k i.val t →
      (C d t ↔ (G d).covered hh k i t)) :
    ENNReal.ofReal |diff (Adaptive.axisRate hh K e F k A i S
      (fun x t ↦ Screen.Accept k i.val t ∧ C (f (Derived.tags x)) t)) -
      diff (axis f hh k i A S G K e F)| ≤
      Levels.Registration.active n (Groups.repeats S m q h) +
      Levels.Registration.active n (Groups.repeats S m q h) := by
  unfold axis
  apply Listing.rate_error
  intro b w inj
  let d := f (Derived.tags w.1)
  obtain ⟨y,view,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) F k
    (A (Derived.tags w.1)) w.1 (ReadTree.cut (FlexEnd.At.cut i b) w.2)
  have same : Groups.outcome hh K e F k A i b w = Groups.transcript hh K e F k A w.1 y := view
  rw [same]
  have real : Levels.Replay.RealLog q hh k (Groups.transcript hh K e F k A w.1 y) :=
    .mk K e F w.1 y (fun _ ↦ false) (A (Derived.tags w.1)) (lim _) room inj
  refine Iff.trans ?_ ((G d).event_iff hh k i K e F w.1 inj y (fun _ ↦ false)
    (A (Derived.tags w.1)) (lim _) room (sound d)).symm
  refine ⟨fun hit ↦ (ok d _ real hit.1).mp hit.2,fun covered ↦ ?_⟩
  obtain ⟨r,test,_⟩ := id covered
  have hit := sound d r _ test
  exact ⟨hit,(ok d _ real hit).mpr covered⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice
