module

public import Proofs.BeeKEM.Security.PhaseLearningPruneExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}

def possible (q k : Nat) (v : Trace m) := Common.clear q (Common.all m) k v

def clean (q k : Nat) (v : Trace m) : Trace m :=
  if possible q k v then v else {v with log := []}

def label (C : Plan m q B W) (k t : Nat) (X : Fin t → Trace m) (j : Fin t) : Fin (B+1) :=
  if possible q k (X j) then (C.label k t (clean q k ∘ X) j).castSucc else Fin.last B

def plan (C : Plan m q B W) : Plan m q (B+1) W where
  pos := Nat.succ_pos _
  field := C.field
  label := label C

variable {bits m q N B W : Nat → Nat}

def plans (C : Plans bits m q N B W) : Plans bits m q N (fun z ↦ B z+1) W :=
  fun z k u ↦ plan (C z k u)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
