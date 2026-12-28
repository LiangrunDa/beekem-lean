module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCode
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckPaths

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

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Options

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {L B W : Nat} {M : Fin L → Online m q B} {G : Feature m q W}

def merge (M : Fin L → Online m q B) : Online m q (L * B) where
  initial i x :=
    let (s,b) := finProdFinEquiv.symm i
    (M s).initial b x
  read i j xs :=
    let (s,b) := finProdFinEquiv.symm i
    (M s).read b j xs

theorem pick (s : Fin L) (b : Fin B) :
    ((merge M).planWith G.cut).selected (finProdFinEquiv (s,b)) t =
      ((M s).planWith G.cut).selected b t := by
  simp only [Pack.RowPlan.selected,Online.planWith,merge,Equiv.symm_apply_apply]

theorem embed {s : Fin L} {b : Fin B} (ok : Between G k (M s) b t) :
    Between G k (merge M) (finProdFinEquiv (s,b)) t := by
  constructor <;> rw [pick]
  · exact ok.initial
  · exact ok.row
  exact ok.wallet

theorem join {s : Fin L} (ok : ∃ b, Between G k (M s) b t) :
    ∃ i, Between G k (merge M) i t := by
  obtain ⟨b,yes⟩ := ok
  exact ⟨_,embed yes⟩

def commands (R : ∀ s, Tick (Routine (M s))) : Routine (merge M) where
  initial i x :=
    let (s,b) := finProdFinEquiv.symm i
    let p := R s
    let res := p.value.initial b x
    ⟨res.value,p.steps + res.steps + 4⟩
  read i j xs :=
    let (s,b) := finProdFinEquiv.symm i
    let p := R s
    let res := p.value.read b j xs
    ⟨res.value,p.steps + res.steps + 4⟩
  initial_value _ _ := (R _).value.initial_value _ _
  read_value _ _ _ := (R _).value.read_value _ _ _

theorem commands_within {R : ∀ s, Tick (Routine (M s))} {p u : Nat}
    (prep : ∀ s, (R s).steps ≤ p) (run : ∀ s, (R s).value.Within u) :
    (commands R).Within (p + u + 4) :=
  ⟨fun _ _ ↦ Nat.add_le_add_right (Nat.add_le_add (prep _) ((run _).initial _ _)) _,
    fun _ _ _ len views ↦ Nat.add_le_add_right
      (Nat.add_le_add (prep _) ((run _).read _ _ _ len views)) _⟩

open Check Check.Paths

theorem line_steps {rs : List (Request (User m))} {st : Pack.Syntax.State (User m)}
    {pre : List (Query (User m))}
    (ok : test F early st pre (Pack.Syntax.line rs) = true) :
    Check.Steps F early pre (Eval.run st rs).log := by
  induction rs generalizing st pre with
  | nil =>
    intro a r b eq
    simp [Eval.run] at eq
  | cons r rs ih =>
    obtain ⟨now,next⟩ := (line_cons ..).mp ok
    rw [Eval.run,Eval.step_eq]
    exact Check.step.mpr ⟨Check.permit_iff.mp now,ih next⟩

theorem verified {rs : List (Request (User m))}
    (ok : verifyList F early rs = true) :
    Check.Steps F early [] (Eval.run none rs).log := by
  rw [verifyList,Eval.branch_eq] at ok
  exact line_steps ok

end Options

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
