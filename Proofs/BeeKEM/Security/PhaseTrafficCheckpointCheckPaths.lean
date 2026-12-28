module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckEvalRun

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

namespace Paths

open Live.Wave
open Pack.Syntax (line)
variable {U R : Type} {m q n : Nat} {P : Suite}
    {F : Feature m q 2} {early : User m → Bool}

inductive Path : Strategy U R → List (Request U) → Bool → Prop
  | stop (b : Bool) : Path (.stop b) [] b
  | ask {r : Request U} {go : R → Strategy U R} {rs : List (Request U)} {b : Bool}
      (y : R) (rest : Path (go y) rs b) : Path (.ask r go) (r :: rs) b

theorem Path.some [Nonempty R] (a : Strategy U R) : ∃ rs b, Path a rs b := by
  induction a with
  | stop b => exact ⟨_,_,.stop b⟩
  | ask _ _ ih =>
    obtain ⟨y⟩ := ‹Nonempty R›
    obtain ⟨_,_,path⟩ := ih y
    exact ⟨_,_,.ask y path⟩

theorem line_cons (st : Pack.Syntax.State (User m)) (pre : List (Query (User m)))
    (r : Request (User m)) (rs : List (Request (User m))) :
    test F early st pre (line (r :: rs)) = true ↔
    let a := Pack.Syntax.step st r
    permit F early pre (r.record a) = true ∧
      test F early a.state (pre ++ [r.record a]) (line rs) = true := by
  cases rs with
  | nil =>
    simp only [line,test,Bool.and_eq_true,List.all_eq_true,and_true,
      List.mem_finRange,implies_true]
  | cons r' tail =>
    rw [line,test,Bool.and_eq_true,List.all_eq_true]
    exact and_congr Iff.rfl ⟨fun h ↦ h 0 (List.mem_finRange _),fun h _ _ ↦ h⟩

theorem verified [Nonempty R] {a : Strategy (User m) R} {st : Pack.Syntax.State (User m)}
    {pre : List (Query (User m))} :
    Follows F early st pre a ↔
      ∀ rs b, Path a rs b → test F early st pre (line rs) = true := by
  induction a generalizing st pre with
  | stop b =>
    constructor
    · intro _ _ _ h
      cases h
      rfl
    exact fun _ ↦ True.intro
  | ask r go ih =>
    constructor
    · intro ok _ _ h
      cases h with
      | ask y p => exact (line_cons ..).mpr ⟨ok.1,(ih y).mp (ok.2 y) _ _ p⟩
    intro all
    obtain ⟨y⟩ := ‹Nonempty R›
    obtain ⟨rs,b,p⟩ := Path.some (go y)
    exact ⟨((line_cons ..).mp (all _ _ (.ask y p))).1,fun z ↦
      (ih z).mpr fun _ _ path ↦ ((line_cons ..).mp (all _ _ (.ask z path))).2⟩

def verifyList (F : Feature m q 2) (early : User m → Bool)
    (rs : List (Request (User m))) : Bool := Eval.branch F early none [] (line rs)

theorem allowed {A : Wide.Player P n m} :
    Allowed F early A ↔
      ∀ initial rs b, Path (A (.inl (.ready initial))) rs b → verifyList F early rs = true := by
  have : Nonempty (Response (User m) P n) := ⟨.inr none⟩
  simp only [Allowed,verified,verifyList,Eval.branch_eq]

theorem performed {rs : List (Request U)} {b : Bool} {tail : Tail U P n}
    {hist : List (Response U P n)} {front : List (Request U)}
    (ok : Path (perform tail front hist) rs b) :
    ∃ ys rest, rs = front ++ rest ∧ Path (tail ys) rest b := by
  induction front generalizing rs hist with
  | nil => exact ⟨hist,rs,rfl,ok⟩
  | cons r front ih =>
    rw [perform] at ok
    cases ok with
    | ask _ p =>
      obtain ⟨ys,rest,rfl,hit⟩ := ih p
      exact ⟨ys,rest,rfl,hit⟩

theorem from_play {rs front : List (Request U)} {b : Bool} {judge : Round.Judge U P n}
    {hello : Response U P n} (ok : Path (Growing.play front judge hello) rs b) :
    rs = front := by
  obtain ⟨ys,rest,eq,p⟩ := performed (tail := fun h ↦ .stop (judge h)) (hist := [hello])
    (front := front) ok
  cases p
  exact eq.trans (List.append_nil _)

variable [DecidableEq U]

theorem execute (I : Public.Inputs U P) (out : Public.Root U P → Bits n)
    (k : Nat) (p : ReadTree.Policy (Bits n)) (a : Strategy U (Response U P n))
    (st : Public.State U P) (j : Nat) (save : Transcript U → Transcript U) :
    ∃ rs b, Path a rs b ∧ ((I.script k st j save a).fill out).eval p =
      save {Eval.run (Pack.Syntax.state st) rs with guess := b} := by
  induction a generalizing st j save with
  | stop b =>
    refine ⟨[],b,.stop b,?_⟩
    rw [Eval.run,Pack.Syntax.dag_project]
    rfl
  | ask r go ih =>
    rw [Public.Inputs.script]
    dsimp only
    obtain ⟨y,eq⟩ := Pack.Syntax.reading_branch out p r j (I.plain k st r)
      (fun y ↦ I.script k (I.plain k st r).state (j+r.cost)
        (fun t ↦ save (t.record r (I.plain k st r))) (go y))
    obtain ⟨rs,b,path,h⟩ := ih y (I.plain k st r).state (j+r.cost)
      (fun t ↦ save (t.record r (I.plain k st r)))
    refine ⟨_,_,.ask y path,eq.trans (h.trans ?_)⟩
    rw [Eval.run,Eval.step_eq,Pack.Syntax.next I k,← Pack.Syntax.actual_record I k]
    rfl

theorem run {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) (A : Game.Player U (Response U P n)) :
    ∃ rs b, Path (A (.inl (.ready (D.initial x)))) rs b ∧
      Public.visible ((D.derived f).game.run A k w (x,y)) = {Eval.run none rs with guess := b} := by
  rw [D.derived_tree]
  exact execute (D.publicInputs x) (fun p ↦ f x p.op (D.rootOutput x p)) k
    (Controller.schedule w y) _ (none,∅) 0 id

end Paths

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
