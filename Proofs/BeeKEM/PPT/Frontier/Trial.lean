module

public import Proofs.BeeKEM.PPT.Frontier.Engine

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Wide.Select.Meter (Actor)

variable {I Y : Type} {input : I ↪ Word} {output : Y ↪ Word}

structure Trial (Y : Type) where
  U : Type
  Ω : Type
  S : Type
  R : Type
  σ : Type
  game : Game U Ω S R
  player : Actor U R σ
  window : Nat
  flags : Nat → Bool
  seed : Ω
  host : S → Nat → List (Query U) → Bool → Word
  user : σ → Word
  request : Request U → Word
  response : R → Word
  ready : R → Word
  score : Transcript U → Y

namespace Trial

variable (e : Trial Y)

abbrev State := Interaction.State e.U e.S e.σ

def atStep (i : Nat) : e.State :=
  (Interaction.step e.game e.player e.window e.flags e.seed)^[i]
    (Interaction.boot e.game e.player e.window e.seed)

def publicPart (s : e.State) : Word := e.host s.st s.counter s.log s.autoWin

def encode (s : e.State) : Word :=
  frame (e.publicPart s,e.user s.actor)

def action : Bool ⊕ Request e.U → Bool × Bool × Word
  | .inl b => (true,b,[])
  | .inr r => (false,false,e.request r)

def ask (s : e.State) (r : Request e.U) : Answer e.S e.R :=
  e.game.call e.window e.seed s.st r
    (if r.cost = 0 then none else some (e.flags s.counter))

def next (s : e.State) (r : Request e.U) : Word :=
  let a := e.ask s r
  e.host a.state (s.counter + r.cost) (s.log ++ [r.record a]) (s.autoWin || a.autoWin)

def value (n : Nat) : Y :=
  e.score (e.game.run (e.player.player n) e.window e.flags e.seed)

def before (s : e.State) (n : Nat) := ∃ i < n, e.atStep i = s

structure Faithful (A : Driver) (B : Service I Y) (x : I) : Prop where
  start : B.start x =
    (e.host (e.game.init e.window e.seed).1 0 [] false, e.ready (e.game.init e.window e.seed).2)
  boot : A.boot (e.ready (e.game.init e.window e.seed).2) =
    e.user (e.player.boot (e.game.init e.window e.seed).2).value
  move : ∀ i ≤ B.count x, A.move (e.user (e.atStep i).actor) =
    e.action (e.player.move (e.atStep i).actor).value
  call : ∀ s, e.before s (B.count x) → ∀ r, (e.player.move s.actor).value = .inr r →
    B.call ((x,e.publicPart s),e.request r) = (e.next s r, e.response (e.ask s r).reply)
  resume : ∀ s, e.before s (B.count x) → ∀ r, (e.player.move s.actor).value = .inr r →
    A.resume (e.user s.actor,e.response (e.ask s r).reply) =
      e.user (e.player.resume s.actor (e.ask s r).reply).value
  emit : ∀ guess, let s := e.atStep (B.count x)
                 B.emit ((x,e.publicPart s),guess) =
                   e.score ⟨e.game.graph s.st,s.log,guess,s.autoWin⟩

def Fits (input : I ↪ Word) (x : I) (c d n : Nat) : Prop :=
  ∀ i ≤ n, (e.encode (e.atStep i)).length ≤ capacity input c d x

variable {e} {A : Driver} {B : Service I Y} {x : I} {c d : Nat}

theorem Faithful.step (ok : e.Faithful A B x) (i : Nat) (hi : i < B.count x) :
    B.advance A x (e.encode (e.atStep i)) = e.encode (e.atStep (i+1)) := by
  have s : e.atStep (i+1) =
      Interaction.step e.game e.player e.window e.flags e.seed (e.atStep i) :=
    Function.iterate_succ_apply' _ _ _
  rw [s,Service.advance]
  simp only [encode,unpair_frame,ok.move i hi.le]
  cases mv : (e.player.move (e.atStep i).actor).value with
  | inl b => simp only [action,ite_true,Interaction.step,mv]
  | inr r =>
    have prev : e.before (e.atStep i) (B.count x) := ⟨i,hi,rfl⟩
    simp only [action,Bool.false_eq_true,ite_false,ok.call _ prev r mv,ok.resume _ prev r mv,
      Interaction.step,mv]
    rfl

theorem Faithful.trace (ok : e.Faithful A B x) (size : e.Fits input x c d (B.count x))
    (i : Nat) (hi : i ≤ B.count x) :
    B.trace A input c d x i = e.encode (e.atStep i) := by
  induction i with
  | zero =>
    have init : B.initial A x = e.encode (e.atStep 0) := by
      simp only [Service.initial,ok.start,ok.boot]
      rfl
    change (B.initial A x).take _ = _
    rw [init,List.take_of_length_le (size 0 hi)]
  | succ i ih =>
    have eq : B.trace A input c d x (i+1) =
        (B.advance A x (B.trace A input c d x i)).take (capacity input c d x) :=
      Function.iterate_succ_apply' _ _ _
    rw [eq, ih (Nat.le_of_succ_le hi),ok.step i hi,List.take_of_length_le (size (i+1) hi)]

theorem Faithful.run (ok : e.Faithful A B x) (size : e.Fits input x c d (B.count x)) :
    B.run A input c d x = e.value (B.count x) := by
  rw [Service.run,ok.trace size _ le_rfl, value, ← Interaction.run_eq]
  change B.result A x (e.encode (e.atStep (B.count x))) =
    e.score (Interaction.finish e.game e.player (e.atStep (B.count x)))
  simp only [Service.result,encode,unpair_frame,ok.move _ le_rfl, Interaction.finish]
  rw [ok.emit]
  cases (e.player.move (e.atStep (B.count x)).actor).value <;> rfl

end Trial

end Proofs.BeeKEM.Security.PPT.Frontier
