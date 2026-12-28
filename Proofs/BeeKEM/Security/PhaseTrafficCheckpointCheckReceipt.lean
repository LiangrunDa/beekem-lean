module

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

namespace Check

namespace Receipt

open Live.Wave
open Pack.Syntax (state)

variable {U Ω T : Type} {P : Suite} {n : Nat}

inductive Kind (U : Type) where
  | ordinary
  | denied
  | reveal (u : U) (i : Nat)
  | challenge (u : U) (i j : Nat)
  deriving DecidableEq

abbrev Taken (U : Type) := Finset (U × Nat)

variable [DecidableEq U]

def lookup (st : Pack.Syntax.State U) (used : Taken U) (u : U) (c : Nat) : Option (U × Nat) :=
  if (u,c) ∈ used then none else st.bind fun g ↦
    (Eval.index g u c).bind fun i ↦
      if i ∈ g.seen ∧ g.author i = u ∧ g.net.isUpdate i = true then some (u,i)
      else none

theorem lookup_eq (s : Public.State U P) (u : U) (c : Nat) :
    lookup (state s) s.2 u c = (Public.read s u c).map (fun p ↦ (p.author,p.op)) := by
  rcases s with ⟨_|g,a⟩
  · simp [lookup,state,Public.read]
  have send (i : Nat) : (Pack.Syntax.project g).net.isUpdate i = g.net.isUpdate i := by
    simp only [Network.isUpdate,Pack.Syntax.project,Pack.Syntax.skeleton]
    cases g.net.msg i <;> rfl
  simp only [lookup,state,Option.map_some,Option.bind_some,Eval.index_eq,Public.read]
  split
  · rfl
  rw [Public.Group.root,show (Pack.Syntax.project g).index u c = g.index u c from rfl]
  cases g.index u c with
  | none => rfl
  | some i =>
    simp only [Option.bind_some,send,show (Pack.Syntax.project g).seen = g.seen from rfl,
      show (Pack.Syntax.project g).author = g.author from rfl]
    split <;> rfl

def read (st : Pack.Syntax.State U) (used : Taken U) (j : Nat) :
    Request U → Kind U × Taken U
  | .challenge u c => match lookup st used u c with
    | none => (.denied,used)
    | some (a,i) => (.challenge a i j,insert (u,c) used)
  | .reveal u c => match lookup st used u c with
    | none => (.denied,used)
    | some (a,i) => (.reveal a i,insert (u,c) used)
  | _ => (.ordinary,used)

def list (st : Pack.Syntax.State U) (used : Taken U) (j : Nat) :
    List (Request U) → List (Kind U)
  | [] => []
  | r :: rs =>
    let a := read st used j r
    a.1 :: list (Eval.step st r).state a.2 (j + r.cost) rs

variable (out : Public.Root U P → Bits n) (policy : ReadTree.Policy (Bits n))

def reply (j : Nat) (r : Request U) (a : Public.Frame U P) : Response U P n :=
  match a.reply with
  | .inl y => .inl y
  | .inr none => .inr none
  | .inr (some p) =>
    if r.cost = 1 then .inr (some (policy (p.op-1) j (out p))) else .inr (some (out p))

omit [DecidableEq U] in
theorem reading (j : Nat) (r : Request U) (a : Public.Frame U P)
    (go : Response U P n → Public.Program U P n T) :
    ((Public.reading r j a go).fill out).eval policy =
      ((go (reply out policy j r a)).fill out).eval policy := by
  unfold Public.reading reply
  cases a.reply with
  | inl => rfl
  | inr v =>
    cases v with
    | none => rfl
    | some p => cases r <;> rfl

def Reflects : Kind U → Response U P n → Prop
  | .ordinary, .inl _ => True
  | .denied, .inr none => True
  | .reveal u i, .inr (some v) => ∃ p, p.author = u ∧ p.op = i ∧ out p = v
  | .challenge u i j, .inr (some v) =>
    ∃ p, p.author = u ∧ p.op = i ∧ policy (i-1) j (out p) = v
  | _, _ => False

variable (I : Public.Inputs U P) (k : Nat)

theorem agree (st : Public.State U P) (j : Nat) (r : Request U) :
    let a := read (state st) st.2 j r
    let b := I.plain k st r
    a.2 = b.state.2 ∧ Reflects out policy a.1 (reply out policy j r b) := by
  cases r with
  | reveal u c | challenge u c =>
    simp only [read,lookup_eq,Public.Inputs.plain,Public.fetch,reply]
    cases Public.read st u c with
    | none => exact ⟨rfl,True.intro⟩
    | some p => exact ⟨rfl,p,rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,True.intro⟩

inductive Walk {R : Type} : Strategy U R → List (Request U) → List R → Bool → Prop
  | stop (b : Bool) : Walk (.stop b) [] [] b
  | ask {r : Request U} {go : R → Strategy U R} {rs : List (Request U)} {ys : List R} {b : Bool}
      (y : R) (rest : Walk (go y) rs ys b) : Walk (.ask r go) (r :: rs) (y :: ys) b

omit [DecidableEq U] in
theorem Walk.path {R : Type} {a : Strategy U R} {rs : List (Request U)}
    {ys : List R} {b : Bool} (walk : Walk a rs ys b) : Paths.Path a rs b := by
  induction walk with
  | stop => exact .stop _
  | ask y _ ih => exact .ask y ih

theorem execute (a : Strategy U (Response U P n))
    (st : Public.State U P) (j : Nat) (save : Transcript U → T) :
    ∃ rs ys b, Walk a rs ys b ∧ List.Forall₂ (Reflects out policy) (list (state st) st.2 j rs) ys ∧
      ((I.script k st j save a).fill out).eval policy =
        save {Eval.run (state st) rs with guess := b} := by
  induction a generalizing st j save with
  | stop b =>
    refine ⟨[],[],b,.stop b,.nil,?_⟩
    rw [Eval.run,Pack.Syntax.dag_project]
    rfl
  | ask r go ih =>
    rw [Public.Inputs.script]
    dsimp only
    rw [reading]
    let y := reply out policy j r (I.plain k st r)
    obtain ⟨rs,ys,b,path,ready,h⟩ := ih y (I.plain k st r).state (j+r.cost)
      (fun t ↦ save (t.record r (I.plain k st r)))
    refine ⟨_,_,_,.ask y path,?_,h.trans ?_⟩
    · obtain ⟨eq,ok⟩ := agree out policy I k st j r
      simp only [list,Eval.step_eq,Pack.Syntax.next I k,eq]
      exact .cons ok ready
    rw [Eval.run,Eval.step_eq,Pack.Syntax.next I k,← Pack.Syntax.actual_record I k]
    rfl

theorem run (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) (A : Game.Player U (Response U P n)) :
    ∃ rs ys b, Walk (A (.inl (.ready (D.initial x)))) rs ys b ∧
      List.Forall₂ (Reflects (fun p ↦ f x p.op (D.rootOutput x p)) (Controller.schedule w y))
        (list none ∅ 0 rs) ys ∧
      Public.visible ((D.derived f).game.run A k w (x,y)) = {Eval.run none rs with guess := b} := by
  rw [D.derived_tree]
  exact execute _ _ (D.publicInputs x) k _ (none,∅) 0 id

end Receipt

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
