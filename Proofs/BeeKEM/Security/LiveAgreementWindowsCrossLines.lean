module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossSyntax

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}
  {label : Trace m → Fin L} {B : Nat}

open VCD.Input.Training

namespace Script.Requests

open Phase.Private.Window
open Phase.Traffic.Checkpoints.Check.Paths

variable {rs : List (Request (User m))} {paths : Fin L → List (Request (User m))}

theorem from_line {P : Suite} {Ω : Type}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (judge : Wave.Round.Judge (User m) P n)
    (rs : List (Request (User m))) :
    let t := (D.derived f).game.run (Growing.play rs judge) k w ω
    (Observe.run Observe.start rs).value.log = t.log ∧
      (Observe.run Observe.start rs).value.dag = t.dag := by
  have path := from_play (reached D f k ω w (Growing.play rs judge))
  have ok := Observe.observes D f k ω w (Growing.play rs judge)
  dsimp only at ok
  rw [path] at ok
  exact ok

def model (m : Nat) : Data (User m) Unit Syntax.UnitSuite 0 where
  anchor := 0
  keys _ := Header.keys Unit
  initial _ _ := ()
  tape _ _ _ := ⟨fun _ ↦ (),fun _ ↦ (),fun _ _ ↦ ()⟩
  encode := ⟨fun _ _ ↦ false, fun _ _ _ ↦ Subsingleton.elim _ _⟩

theorem records (k : Nat) (hit : t ∈ (Syntax.line rs).records none) :
    t.log = (Observe.run Observe.start rs).value.log ∧
      RealLog (Last.front k t).dag (Last.front k t).log := by
  let ω : Coins Unit (Bits 0) := ((),fun _ _ ↦ false)
  let A : Wide.Player Syntax.UnitSuite 0 m := Growing.play rs (fun _ ↦ t.guess)
  have showRun := Syntax.line_derived (model m) Data.unchanged k ω.1 ω.2
    (fun _ ↦ false) hit
  rw [← showRun]
  exact ⟨(from_line (model m) Data.unchanged k ω (fun _ ↦ false)
    (fun _ ↦ t.guess) rs).1.symm,actual (model m) Data.unchanged k ω (fun _ ↦ false) A k⟩

theorem inspect_lines
    (pass : ∀ i, ∀ v : Trace m,
      v.log = latest k (Observe.run Observe.start (paths i)).value.log →
      RealLog v.dag v.log → BeePred v.dag k v.log →
      (maxima q v).card ≤ d ∧
        ∀ j : Wide.Slot q, Common.Targets (Common.all m) v.log j → Handoff v.dag v.log j) :
    inspect (fun i ↦ (paths i).filter keep) q d k (Syntax.lines paths) = true := by
  apply inspect_iff.mpr
  intro u mem
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp mem
  change u ∈ (Syntax.line (paths i)).records none at hit
  obtain ⟨eq,real⟩ := records k hit
  have log : (Last.front k u).log =
      latest k (Observe.run Observe.start (paths i)).value.log :=
    congrArg (latest k) eq
  obtain ⟨few,yes⟩ := pass i _ log real (Last.front_safe k _)
  refine ⟨Catalog.of_prefix _ few i ?_,Checked.clear
    (fun j target ↦ (yes j target).rule real.toEntryLog) real.toEntryLog (Last.front_safe k u)⟩
  rw [log]
  refine List.IsPrefix.trans ((latest_pre ..).filter _) ?_
  exact ⟨[],(List.append_nil _).trans (erase Observe.start Observe.start (paths i) rfl rfl)⟩

end Script.Requests
end Projection
end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
