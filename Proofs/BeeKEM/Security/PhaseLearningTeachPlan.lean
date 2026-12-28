module

public import Proofs.BeeKEM.Security.PhaseLearningTeachExceptions
public import Proofs.BeeKEM.Security.CommonPackFeatureSmall

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature throughRow)
open Pack.Feature (Cell)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k D : Nat}

structure Plan (m q B W : Nat) where
  pos : 0 < B
  field : Feature m q W
  keep : Trace m → Bool
  group : Trace m → Fin B

namespace Plan

variable (C : Plan m q B W) (v : Trace m)

def required : Cell m q W → Bool
  | .inl u => (least q v).initial u
  | .inr (s,w) => (least q v).row s && (C.field.get s (throughRow s v.log) == w)

def mark (i : Fin B) (c : Cell m q W) : Bool :=
  C.keep v && (C.group v == i) && C.required v c

def report (a : Fin B × Cell m q W) : Prop := C.mark v a.1 a.2 = true

theorem report_iff {i : Fin B} {c : Cell m q W} :
    C.report v (i,c) ↔ C.keep v = true ∧ C.group v = i ∧ C.required v c = true := by
  simp only [report,mark,Bool.and_eq_true,beq_iff_eq,and_assoc]

def learn (P : Suite) (h : Nat) (Y : Fin t → Trace m) : Policy P m q h B where
  pos := C.pos
  slice := throughRow
  causal := Pack.causal_through
  use := Common.all m
  initial i u _ := (List.finRange t).any fun j ↦ C.mark (Y j) i (.inl u)
  read i s _ _ xs := (List.finRange t).any fun j ↦ C.mark (Y j) i (.inr (s,C.field.get s xs))

def picked (Y : Fin t → Trace m) (i : Fin B) : Mask m q where
  initial u := (List.finRange t).any fun j ↦ C.mark (Y j) i (.inl u)
  row s := (List.finRange t).any fun j ↦ C.mark (Y j) i (C.field.row v s)

theorem picked_initial (Y : Fin t → Trace m) (i : Fin B) (u : User m) :
    (C.picked v Y i).initial u = true ↔ ∃ j, C.report (Y j) (i,.inl u) := by
  simp only [picked, List.any_eq_true,List.mem_finRange,true_and,report]

theorem picked_row (Y : Fin t → Trace m) (i : Fin B) (s : Wide.Slot q) :
    (C.picked v Y i).row s = true ↔ ∃ j, C.report (Y j) (i,C.field.row v s) := by
  simp only [picked, List.any_eq_true,List.mem_finRange,true_and,report]

theorem qualifies (Y : Fin t → Trace m) (x : Draw P m q h) :
    (Policy.profile (fun _ ↦ C.learn P h Y) x).Qualifies k v ↔
      ∃ i, ValidMask (Common.all m) k v (C.picked v Y i) := Iff.rfl

end Plan

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
