module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckBool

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

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {l : View}

variable {pre post front back : List (Query (User m))}
open Pack (issued)

variable {P : Suite} {Ω : Type} {n : Nat}

theorem Follows.replay {a : Strategy (User m) (Pack.Syntax.Response (User m) P n)}
    (I : Public.Inputs (User m) P) (out : Public.Root (User m) P → Bits n)
    (p : ReadTree.Policy (Bits n)) (k : Nat) (st : Public.State (User m) P)
    (j : Nat) (save : Transcript (User m) → Transcript (User m))
    (h : Follows F early (Pack.Syntax.state st) pre a) :
    ∃ t : Trace m, Steps F early pre t.log ∧ ((I.script k st j save a).fill out).eval p = save t := by
  induction a generalizing st j pre save with
  | stop b =>
    refine ⟨⟨Public.graph st,[],b,false⟩,?_,rfl⟩
    intro left r right eq
    simp at eq
  | ask r next ih =>
    rw [Public.Inputs.script]
    dsimp only
    obtain ⟨y,eq⟩ := Pack.Syntax.reading_branch out p r j (I.plain k st r)
      (fun y ↦ I.script k (I.plain k st r).state (j+r.cost)
        (fun t ↦ save (t.record r (I.plain k st r))) (next y))
    have more := h.2 y
    rw [Pack.Syntax.next I k] at more
    obtain ⟨t,rule,same⟩ := ih y (I.plain k st r).state (j+r.cost)
      (fun t ↦ save (t.record r (I.plain k st r))) more
    refine ⟨t.record r (Pack.Syntax.step (Pack.Syntax.state st) r),
      step.mpr ⟨permit_iff.mp h.1,rule⟩,?_⟩
    rw [Pack.Syntax.actual_record I k]
    exact eq.trans same

variable {A : Wide.Player P n m} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

local notation "visible" => Public.visible (Game.run (Source.game (Data.derived D f)) A k w ω)

theorem Allowed.steps (ok : Allowed F early A) : Steps F early [] (visible).log := by
  rw [D.derived_tree]
  obtain ⟨t,h,eq⟩ := Follows.replay (a := A (.inl (.ready (D.publicInputs ω.1).initial)))
    (D.publicInputs ω.1) (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) (Controller.schedule w ω.2)
    k (none,∅) 0 id (ok (D.initial ω.1))
  rw [Public.Inputs.tree,eq]
  exact h

theorem Allowed.checked (ok : Allowed F early A) :
    Checked (r := 0) F (fun _ ↦ flag q (preMark early)) visible :=
  (ok.steps D f k w ω).checked (Timing.actual_derived D k ω w A f)
    (Learning.Replayed.derived D f A k w ω.1 ω.2)
    (Opening.chronology D f A k w ω) (ordered D f A k w ω)

theorem Allowed.cover (ok : Allowed F early A) (safe : BeePred (visible).dag k (visible).log) :
    Common.clear q (Common.all m) k visible = true :=
  ((ok.checked D f k w ω).suitable (Truth.derived D f A k w ω).log safe).clear

theorem Allowed.original (ok : Allowed F early A)
    (safe : BeePred (D.controller.source.game.run A k w ω).dag k
      (D.controller.source.game.run A k w ω).log) :
    Common.clear q (Common.all m) k (D.controller.source.game.run A k w ω) = true := by
  rw [← D.original_run] at safe ⊢
  exact ok.cover D _ k w ω safe

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
