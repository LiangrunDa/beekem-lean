module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocalPlayer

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

namespace Counter

namespace Local

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

abbrev Board (m L : Nat) := Fin L → Option (Context m)

namespace Board

variable {L : Nat} {E : Fin L → User m → Bool} {R : Board m L}
    {Y : Type} {go : Strategy (User m) Y} {a : Request (User m)}
    {rs : List (Request (User m))} {b : Bool}

def beginAt (m q L : Nat) : Board m L := fun _ ↦ some (boot m q)

def move (F : Feature m q 2) (E : Fin L → User m → Bool)
    (R : Board m L) (a : Request (User m)) : Board m L :=
  fun i ↦ (R i).bind fun c ↦
    if allows F (E i) c a then some (next F (E i) c a) else none

def alive (R : Board m L) : Bool := decide (∃ i, (R i).isSome = true)

theorem alive_iff : alive R = true ↔ ∃ i c, R i = some c := by
  simp only [alive,decide_eq_true_eq,Option.isSome_iff_exists]

theorem alive_start (pos : 0 < L) : alive (beginAt m q L) = true :=
  alive_iff.mpr ⟨⟨0,pos⟩,_,rfl⟩

theorem kept {i : Fin L} {c : Context m} :
    move F E R a i = some c ↔
      ∃ old, R i = some old ∧ allows F (E i) old a = true ∧ next F (E i) old a = c := by
  simp only [move,Option.bind_eq_some_iff]
  refine exists_congr fun d ↦ and_congr Iff.rfl ?_
  cases allows F (E i) d a <;> simp

theorem shrinking (pass : alive (move F E R a) = true) : alive R = true := by
  obtain ⟨i,_,yes⟩ := alive_iff.mp pass
  obtain ⟨old,h,_⟩ := kept.mp yes
  exact alive_iff.mpr ⟨i,old,h⟩

def Survives (F : Feature m q 2) (E : Fin L → User m → Bool) (R : Board m L) :
    Strategy (User m) Y → Prop
  | .stop _ => True
  | .ask a next =>
    let R' := move F E R a
    alive R' = true ∧ ∀ y, Survives F E R' (next y)

def Closed (F : Feature m q 2) (E : Fin L → User m → Bool)
    (Inv : Board m L → Strategy (User m) Y → Prop) : Prop :=
  ∀ R r go, Inv R (.ask r go) → alive R = true →
    alive (move F E R r) = true ∧ ∀ y, Inv (move F E R r) (go y)

theorem Closed.live {Inv : Board m L → Strategy (User m) Y → Prop}
    (rule : Closed F E Inv) (base : Inv R go) (current : alive R = true) :
    Survives F E R go := by
  induction go generalizing R with
  | stop => trivial
  | ask a k ih =>
    obtain ⟨ok,step⟩ := rule R a k base current
    exact ⟨ok,fun y ↦ ih y (step y) ok⟩

theorem Survives.complete (ok : Survives F E R go) (current : alive R = true)
    (path : Check.Paths.Path go rs b) :
    ∃ i c, R i = some c ∧ test F (E i) c rs = true := by
  induction path generalizing R with
  | stop =>
    obtain ⟨i,c,h⟩ := alive_iff.mp current
    exact ⟨i,c,h,rfl⟩
  | ask y _ ih =>
    obtain ⟨i,c,h,pass⟩ := ih (ok.2 y) ok.1
    obtain ⟨old,prev,yes,rfl⟩ := kept.mp h
    exact ⟨i,old,prev,by simp only [test,yes,pass,Bool.true_and]⟩

theorem Survives.of_one {i : Fin L} {c : Context m}
    (old : R i = some c) (ok : Follows F (E i) c go) : Survives F E R go := by
  induction go generalizing R c with
  | stop => trivial
  | ask r k ih =>
    have success : move F E R r i = some (next F (E i) c r) :=
      kept.mpr ⟨c,old,ok.1,rfl⟩
    exact ⟨alive_iff.mpr ⟨i,_,success⟩,fun y ↦ ih y success (ok.2 y)⟩

variable {P : Suite} {Ω : Type} {n : Nat} {A : Wide.Player P n m}

def Covers (F : Feature m q 2) (E : Fin L → User m → Bool) (A : Wide.Player P n m) : Prop :=
  ∀ init, Survives F E (beginAt m q L) (A (.inl (.ready init)))

theorem Covers.of_one {i : Fin L} (ok : Allowed F (E i) A) : Covers F E A :=
  fun init ↦ Survives.of_one (i := i) rfl (ok init)

theorem Covers.of_closed
    {Inv : Board m L → Strategy (User m) (Pack.Syntax.Response (User m) P n) → Prop}
    (pos : 0 < L) (rule : Closed F E Inv)
    (base : ∀ init, Inv (beginAt m q L) (A (.inl (.ready init)))) :
    Covers F E A :=
  fun init ↦ rule.live (base init) (alive_start pos)

variable (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem Covers.last (a : Nat) (pos : 0 < L) (ok : Covers F E A) :
    ∃ i b, Between F a (table q (E i)) b
      (Private.Window.Last.front a (Public.visible ((D.derived f).game.run A k w ω))) := by
  obtain ⟨rs,b,path,eq⟩ := Check.Paths.run D f k ω.1 ω.2 w A
  obtain ⟨i,c,h,pass⟩ := (ok _).complete (alive_start pos) path
  obtain rfl := Option.some.inj h
  obtain ⟨s,valid⟩ := Local.complete start pass
  let t := Public.visible ((D.derived f).game.run A k w ω)
  have log : t.log = (Recovery.Quick.run none rs).log := by
    rw [Recovery.Quick.run_eq]
    have tr := congrArg Transcript.log eq
    exact tr
  have permitted : Valid F (E i) t.log s := by rw [log]; exact valid
  exact ⟨i,Schedule.last D f k ω w A a (Valid.schedule (t := t) permitted
    (Learning.Replayed.derived D f A k w ω.1 ω.2) (Timing.actual_derived D k ω w A f)
    (Opening.chronology D f A k w ω) (Traffic.ordered D f A k w ω))⟩

end Board

end Local

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
