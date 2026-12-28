module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckFamily
public import Proofs.BeeKEM.Security.CommonIntervalValid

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

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

def table (q : Nat) (early : User m → Bool) : Online m q (q+2) where
  initial b x := decide (0 < b.val) && !early x
  read b j xs := decide (j.val+1 = b.val ∨
    j.val+1 < b.val ∧ Feature.unpack 2 xs = some 1)

theorem pick_first (i : Wide.Slot q) (x : User m) :
    (((table q early).planWith F.cut).selected i.succ t).initial x = true ↔
    preMark early x := by
  change (decide (0 < i.val+1) && !early x) = true ↔ _
  simp [preMark]

theorem pick_row (i j : Wide.Slot q) :
    (((table q early).planWith F.cut).selected i.succ t).row j = true ↔
    j = i ∨ j < i ∧ label F t j = 1 := by
  change decide (j.val+1 = i.val+1 ∨
    j.val+1 < i.val+1 ∧ Feature.unpack 2 (F.cut j t.log) = some 1) = true ↔ _
  simp only [decide_eq_true_eq,Nat.succ.injEq,Nat.succ_lt_succ_iff,Feature.cut,
    Feature.unpack_key,Option.some.injEq,Fin.ext_iff,Fin.lt_def,Names.label]

theorem blank :
    ((table q early).planWith F.cut).selected 0 t = Common.Interval.blank m q := by
  rfl

private theorem same {M N : Mask m q} (h : M.initial = N.initial) (e : M.row = N.row) :
    M = N := by
  cases M
  cases N
  exact congrArg₂ Mask.mk h e

theorem pick (i : Wide.Slot q) :
    ((table q early).planWith F.cut).selected i.succ t =
      (flag q (preMark early)).mask F t i := by
  apply same
  · funext x
    rw [Bool.eq_iff_iff,pick_first,first_iff]
    rfl
  funext j
  rw [Bool.eq_iff_iff,pick_row,row_iff]
  rfl

def Previous (F : Feature m q 2) (t : Trace m) : Prop :=
  ∀ j i : Wide.Slot q, Targets (Common.all m) t.log j → Targets (Common.all m) t.log i →
    j < i → label F t j = 1

theorem Previous.plain (t : Trace m) : Previous (every m q) t := fun _ _ _ _ _ ↦ rfl

theorem valid {i : Wide.Slot q}
    (good : Suitable (r := 0) F (fun _ ↦ flag q (preMark early)) k t)
    (direct : Direct F (preMark early) t) (marked : Previous F t)
    (last : Common.Interval.Latest (Common.all m) t.log i) :
    ValidMask (Common.all m) k t (((table q early).planWith F.cut).selected i.succ t) := by
  obtain ⟨_,fit⟩ := good i last.hit
  refine ⟨?_,?_,by rw [pick]; exact fit.wallet⟩
  · intro j hit
    rw [pick_row]
    exact (last.last _ hit).eq_or_lt.imp_right fun lt ↦ ⟨lt,marked j i hit last.hit lt⟩
  intro j use
  have le : j ≤ i :=
    (pick_row .. |>.mp use).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
  exact ⟨fun x leaf ↦ (pick_first i x).mpr (direct.starts j x leaf),
    fun a row ↦ (pick_row i a).mpr (.inr ⟨row.lt.trans_le le,direct.posted j a row⟩)⟩

theorem exists_between
    (good : Suitable (r := 0) F (fun _ ↦ flag q (preMark early)) k t)
    (direct : Direct F (preMark early) t) (marked : Previous F t) :
    ∃ b, Between F k (table q early) b t := by
  by_cases hit : ∃ i : Wide.Slot q, Targets (Common.all m) t.log i
  · obtain ⟨i,last⟩ := Common.Interval.exists_latest hit
    exact ⟨_,of_valid (valid good direct marked last)⟩
  refine ⟨0,of_valid ?_⟩
  change ValidMask (Common.all m) k t _
  rw [blank]
  exact Common.Interval.valid_of_empty hit

def routine (q : Nat) (early : User m → Bool) : Routine (table q early) where
  initial b x :=
    let marks := List.ofFn early
    let idx : Fin marks.length := ⟨x.val,by simpa only [marks,List.length_ofFn] using x.isLt⟩
    ⟨decide (0 < b.val) && !(marks.get idx),x.val+5⟩
  read b j xs := ⟨decide (j.val+1 = b.val ∨
    j.val+1 < b.val ∧ Feature.unpack 2 xs = some 1),12⟩
  initial_value b x := by simp only [List.get_eq_getElem,List.getElem_ofFn,table]
  read_value _ _ _ := rfl

theorem within (q : Nat) (early : User m → Bool) : (routine q early).Within (m+12) := by
  constructor
  · intro b x
    change x.val+5 ≤ m+12
    omega
  intro b j xs _ _
  exact Nat.le_add_left _ _

theorem earlier {pre xs : List (Query (User m))}
    (ok : Check.Steps F early [] xs) (h : pre <+: xs) : Check.Steps F early [] pre := by
  obtain ⟨rest,rfl⟩ := h
  intro l a r eq
  exact ok l a (r ++ rest) (by simp [eq])

theorem Previous.shorten (prev : Previous F t) (sub : w.log <+: t.log) :
    Previous F w := by
  intro j i hit top lt
  have extend {v : Wide.Slot q} :
      Targets (Common.all m) w.log v → Targets (Common.all m) t.log v := by
    rintro ⟨⟨u,c,on,asked⟩,a,up⟩
    exact ⟨⟨u,c,on,sub.subset asked⟩,a,sub.subset up⟩
  have mark := prev j i (extend hit) (extend top) lt
  obtain ⟨a,up⟩ := hit.2
  obtain ⟨tail,eq⟩ := sub
  rw [Names.label,← eq,Learning.Journey.cut_before (s := j) tail ⟨_,up,rfl⟩] at mark
  exact mark

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
