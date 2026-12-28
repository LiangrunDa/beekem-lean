module

public import Proofs.BeeKEM.Security.PhaseLearningTeachSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Labeling (Location)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k : Nat}

variable (C : Plan m q B W)

def data (Y : Fin t → Trace m) : Labeling (Fin t) m q B :=
  C.field.data Y (C.group ∘ Y) (Common.all m)

def learn (P : Suite) (h : Nat) (C : Plan m q B W)
    (Y : Fin t → Trace m) : Policy P m q h B where
  pos := C.pos
  slice := throughRow
  causal := Pack.causal_through
  use := Common.all m
  initial i u _ := (data C Y).train.online.initial i u
  read i s _ _ xs := (challengeCount xs == 0) &&
    (data C Y).train.online.read i s (Feature.key m (C.field.get s xs))

def selectMask (D : Online m q B) (v : Trace m) : Mask m q :=
  (D.planWith C.field.cut).selected (C.group v) v

def early (v : Trace m) (M : Mask m q) : Mask m q where
  initial := M.initial
  row s := (challengeCount (throughRow s v.log) == 0) && M.row s

def Positive (v : Trace m) (M : Mask m q) : Prop :=
  (∀ s, Targets (Common.all m) v.log s → M.row s = true) ∧ M.Rostered v.dag v.log

noncomputable def model (Y : Fin t → Trace m) : Online m q B := (data C Y).smallest

def fitsSample (Y : Fin t → Trace m) (v : Trace m) : Prop :=
  Positive v (selectMask C (model C Y) v)

theorem trained (Y : Fin t → Trace m) (i : Fin t) : fitsSample C Y (Y i) :=
  (data C Y).closed_smallest i

theorem online (Y : Fin t → Trace m) (v : Trace m) (x : Draw P m q h) :
    ((learn P h C Y).plan (table x)).selected (C.group v) v =
      early v (selectMask C (model C Y) v) := by
  unfold learn model
  rw [Labeling.train_eq]
  rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure
