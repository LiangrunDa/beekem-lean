module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineCover
public import Proofs.BeeKEM.Security.SelectLevelsGrowRecover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

open Cost (Tick ViewBound)
open Select.Meter.Log (testAll testAll_steps testAll_value testBound test_poly)
open Replay (anchor anchor_value)

namespace Charge

variable {M : Profile m q} {Y : Grow.Checks m q} {u : Nat}

theorem fixed_iff :
    (fixed F (Evidence.byLog q h 0 t)).Valid M ↔
      (Evidence.byLog q h 0 t).Valid M ∧ Neighborhood.Sub M.leaves F := by
  refine ⟨fun ok ↦ ?_,fun ⟨ok,sub⟩ ↦ fixed_valid ok sub⟩
  have clear := (Evidence.wallet (z := HeaderLog.label (Evidence.separate m q h))).mp
    (Profile.outside_zero M t)
  exact ⟨⟨clear.1,fun j ↦ ⟨clear.2 j,(ok.2 j).2⟩⟩,
    ok.1,fun j on ↦ (ok.2 j).1 (of_decide_eq_true on)⟩

def sub (F : Mask m q) (M : Profile m q) : Tick Bool :=
  let ini := testAll (m+1) fun x ↦ ⟨decide (M.initial x = true → F.initial x = true),5⟩
  let row := testAll (q+1) fun j ↦ ⟨decide (0 < M.keep j → F.row j = true),5⟩
  ini.both row

theorem sub_iff : (sub F M).value = true ↔ Neighborhood.Sub M.leaves F := by
  simp only [sub,Tick.both_true,testAll_value,List.all_eq_true,List.mem_finRange,
    true_implies,decide_eq_true_eq,Neighborhood.Sub,Profile.leaves]

def limit (F : Mask m q) (Y : Grow.Checks m q) : Grow.Checks m q :=
  fun M ↦ (Y M).both (sub F M)

theorem reads (ok : Grow.Reads (Evidence.byLog q h 0 t) Y) (F : Mask m q) :
    Grow.Reads (fixed F (Evidence.byLog q h 0 t)) (limit F Y) := by
  intro M
  rw [limit,Tick.both_true,ok,sub_iff,fixed_iff]

def limitFee (m q u : Nat) := u + (testBound (m+1) 5 + testBound (q+1) 5 + 1) + 1

theorem limit_steps (small : ∀ M, (Y M).steps ≤ u) (F : Mask m q) (M : Profile m q) :
    (limit F Y M).steps ≤ limitFee m q u := by
  unfold limit sub Tick.both limitFee
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add (small _)
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add <;> apply testAll_steps <;> exact fun _ ↦ le_rfl

theorem limit_poly {m q u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pu : PolyBound u) : PolyBound (fun z ↦ limitFee (m z) (q z) (u z)) :=
  let one := PolyBound.const 1
  let a := test_poly (pm.add one) (PolyBound.const 5)
  let b := test_poly (pq.add one) (PolyBound.const 5)
  (pu.add ((a.add b).add one)).add one

theorem record_anchor (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (pad : Bits n) (i j : Slot q) (b : Bool) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (B : Player P n m)
    (vs : Fin h → Version P) (d : Fin h → Bits n) (M : Profile m q) :
    (anchor (record hh g fill k pad i j b pool w aux B vs d M).log).value ≤ q+1 := by
  let D := driver hh g fill pad j pool w aux vs d M
  have sync : Driver.Match (q+1) D D :=
    ⟨rfl,rfl,rfl,fun _ _ _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  have ok := sync.segment k (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad)
    (Nat.succ_pos _) (s := (none,∅)) trivial (Nat.succ_pos _)
    (B (.inl (.ready D.input.initial)))
  rw [anchor_value,record_run]
  let run := D.run k (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad) (none,∅)
    (B (.inl (.ready D.input.initial)))
  change ((first run.log).map Prod.fst).getD 0 ≤ q+1
  cases e : first run.log with
  | none => exact Nat.zero_le _
  | some z => exact ok.bound z e

end Charge

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
