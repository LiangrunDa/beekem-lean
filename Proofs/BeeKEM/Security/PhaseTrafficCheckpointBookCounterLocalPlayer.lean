module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocalProof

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

open Recovery.Quick (step run)
open Check.Paths (Path)

abbrev Context (m : Nat) :=
  Pack.Syntax.State (User m) × List (Query (User m)) × State

def boot (m q : Nat) : Context m := (none,[],initial q)

def query (ctx : Context m) (r : Request (User m)) :=
  r.record (step ctx.1 r)

def observe (F : Feature m q 2) (early : User m → Bool) (ctx : Context m) (r : Request (User m)) :=
  notice F early ctx.2.1 (query ctx r)

def next (F : Feature m q 2) (early : User m → Bool) (ctx : Context m) (r : Request (User m)) :
    Context m :=
  ((step ctx.1 r).state,ctx.2.1 ++ [query ctx r],(observe F early ctx r).step ctx.2.2)

def allows (F : Feature m q 2) (early : User m → Bool) (ctx : Context m) (r : Request (User m)) :=
  (observe F early ctx r).accepts ctx.2.2

variable {Y : Type} {ctx : Context m} {r₀ : Request (User m)}
  {go : Strategy (User m) Y} {rs : List (Request (User m))} {b : Bool}

theorem advance (prior : Valid F early ctx.2.1 ctx.2.2) (pass : allows F early ctx r₀ = true) :
    Valid F early (next F early ctx r₀).2.1 (next F early ctx r₀).2.2 :=
  prior.extend pass

def Closed (F : Feature m q 2) (early : User m → Bool)
    (Inv : Context m → Strategy (User m) Y → Prop) : Prop :=
  ∀ ctx r go, Inv ctx (.ask r go) → Valid F early ctx.2.1 ctx.2.2 →
    allows F early ctx r = true ∧ ∀ y, Inv (next F early ctx r) (go y)

def Follows (F : Feature m q 2) (early : User m → Bool) (ctx : Context m) :
    Strategy (User m) Y → Prop
  | .stop _ => True
  | .ask r go => allows F early ctx r = true ∧ ∀ y, Follows F early (next F early ctx r) (go y)

theorem Closed.follows {Inv : Context m → Strategy (User m) Y → Prop}
    (closed : Closed F early Inv) (start : Inv ctx go) (prior : Valid F early ctx.2.1 ctx.2.2) :
    Follows F early ctx go := by
  induction go generalizing ctx with
  | stop => trivial
  | ask r go ih =>
    obtain ⟨allowed,step⟩ := closed ctx r go start prior
    exact ⟨allowed,fun y ↦ ih y (step y) (advance prior allowed)⟩

def test (F : Feature m q 2) (early : User m → Bool) (ctx : Context m) :
    List (Request (User m)) → Bool
  | [] => true
  | r :: rs => allows F early ctx r && test F early (next F early ctx r) rs

private theorem both {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  simp only [Bool.and_eq_true]

theorem Follows.pass (ok : Follows F early ctx go) (path : Path go rs b) :
    test F early ctx rs = true := by
  induction path generalizing ctx with
  | stop => rfl
  | ask y _ ih =>
    exact both.mpr ⟨ok.1,ih (ok.2 y)⟩

theorem follows_iff [Nonempty Y] :
    Follows F early ctx go ↔ ∀ rs b, Path go rs b → test F early ctx rs = true := by
  refine ⟨fun yes _ _ p ↦ yes.pass p,?_⟩
  induction go generalizing ctx with
  | stop => exact fun _ ↦ True.intro
  | ask r go ih =>
    intro ok
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨rs,b,p⟩ := Path.some (go y)
    refine ⟨(both.mp (ok _ _ (.ask y p))).1,?_⟩
    intro z
    exact ih z fun _ _ p ↦ (both.mp (ok _ _ (.ask z p))).2

theorem complete (prior : Valid F early ctx.2.1 ctx.2.2)
    (ok : test F early ctx rs = true) :
    ∃ final, Valid F early (ctx.2.1 ++ (run ctx.1 rs).log) final := by
  induction rs generalizing ctx with
  | nil => exact ⟨_,by simpa only [run,List.append_nil] using prior⟩
  | cons r rs ih =>
    obtain ⟨here,later⟩ := both.mp ok
    obtain ⟨s,h⟩ := ih (advance prior here) later
    exact ⟨s,by simpa [next,run,query,Transcript.record] using h⟩

variable {K : Suite} {Ω : Type} {n : Nat} {A : Wide.Player K n m}

def Allowed (F : Feature m q 2) (early : User m → Bool) (A : Wide.Player K n m) : Prop :=
  ∀ init, Follows F early (boot m q) (A (.inl (.ready init)))

theorem Allowed.of_closed {Inv : Context m → Strategy (User m) (Pack.Syntax.Response (User m) K n) → Prop}
    (closed : Closed F early Inv) (base : ∀ init, Inv (boot m q) (A (.inl (.ready init)))) :
    Allowed F early A :=
  fun init ↦ closed.follows (base init) start

variable (D : Data (User m) Ω K n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem Allowed.valid (ok : Allowed F early A) :
    ∃ final, Valid F early ((D.derived f).game.run A k w ω).log final := by
  obtain ⟨rs,b,path,eq⟩ := Check.Paths.run D f k ω.1 ω.2 w A
  obtain ⟨s,v⟩ := complete start ((ok _).pass path)
  have log := congrArg Transcript.log eq
  have h : ((D.derived f).game.run A k w ω).log = (Check.Eval.run none rs).log :=
    log
  rw [h,← Recovery.Quick.run_eq]
  exact ⟨s,v⟩

theorem Allowed.schedule (ok : Allowed F early A) :
    Schedule F early (Public.visible ((D.derived f).game.run A k w ω)) := by
  obtain ⟨_,cert⟩ := ok.valid D f k w ω
  exact Valid.schedule (t := Public.visible ((D.derived f).game.run A k w ω)) cert
    (Learning.Replayed.derived D f A k w ω.1 ω.2) (Timing.actual_derived D k ω w A f)
    (Opening.chronology D f A k w ω) (Traffic.ordered D f A k w ω)

theorem Allowed.last (a : Nat) (ok : Allowed F early A) :
    ∃ b, Between F a (table q early) b
      (Private.Window.Last.front a (Public.visible ((D.derived f).game.run A k w ω))) :=
  Schedule.last D f k ω w A a (ok.schedule D f k w ω)

end Local

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
