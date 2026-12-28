module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastAccept
public import Proofs.BeeKEM.Security.PhasePrivateBinaryLower

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Cost (Tick)

variable {U R σ Ω T : Type}

def decideAs (b : Bool) : Strategy U R → Strategy U R
  | .stop v => .stop (v == b)
  | .ask r next => .ask r (fun y ↦ decideAs b (next y))

def vote (b : Bool) (A : Game.Player U R) : Game.Player U R :=
  fun y ↦ decideAs b (A y)

def answer (b : Bool) (t : Transcript U) : Transcript U :=
  {t with guess := t.guess == b}

theorem execute (b : Bool) (G : Game U Ω T R) (k : Nat) (x : Ω) (w : Nat → Bool)
    (j : Nat) (s : T) (a : Strategy U R) :
    G.execute k x w j s (decideAs b a) = answer b (G.execute k x w j s a) := by
  induction a generalizing j s with
  | stop => rfl
  | ask r n ih =>
    simp only [decideAs,Game.execute,ih]
    rfl

theorem run_vote (b : Bool) (G : Game U Ω T R) (A : Game.Player U R)
    (k : Nat) (w : Nat → Bool) (x : Ω) :
    G.run (vote b A) k w x = answer b (G.run A k w x) :=
  execute b G k x w _ _ _

theorem bounded (b : Bool) {q : Nat} {A : Game.Player U R} (lim : Game.QueryBound A q) :
    Game.QueryBound (vote b A) q := by
  intro y
  have ok := lim y
  clear lim
  unfold vote
  generalize A y = a at ok ⊢
  induction a generalizing q with
  | stop => trivial
  | ask r n ih =>
    cases q with
    | zero => exact False.elim ok
    | succ q => exact fun a ↦ ih a (ok a)

def decideMove (b : Bool) : Nat → Bool ⊕ Request U → Bool ⊕ Request U
  | 0, a => .inl (Actor.final a == b)
  | _+1, .inl v => .inl (v == b)
  | _+1, .inr r => .inr r

def compile (q : Nat) (b : Bool) (A : Actor U R σ) : Actor U R (Nat × σ) where
  boot y := let v := A.boot y; ⟨(q,v.value),v.steps+2⟩
  move s := let v := A.move s.2; ⟨decideMove b s.1 v.value,v.steps+5⟩
  resume s y := let v := A.resume s.2 y; ⟨(s.1-1,v.value),v.steps+4⟩

theorem compile_eq (q : Nat) (b : Bool) (A : Actor U R σ) (n : Nat) (s : σ) :
    (compile q b A).compile n (n,s) = decideAs b (A.compile n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Actor.compile,Actor.compile]
    cases h : (A.move s).value with
    | inl v => simp only [compile,h,decideMove,decideAs]
    | inr r =>
      simp only [compile,h,decideMove,decideAs,Nat.succ_sub_one]
      exact congrArg (Strategy.ask r) (funext fun y ↦ ih _)

theorem player_eq (q : Nat) (b : Bool) (A : Actor U R σ) :
    (compile q b A).player q = vote b (A.player q) :=
  funext fun y ↦ compile_eq q b A q (A.boot y).value

theorem requested {n : Nat} {b : Bool} {a : Bool ⊕ Request U} {r : Request U}
    (hit : decideMove b n a = .inr r) : a = .inr r := by
  cases n <;> cases a <;> simp_all [decideMove]

theorem reached {q d : Nat} {b : Bool} {A : Actor U R σ} {s : Nat × σ}
    (ok : (compile q b A).Reached d s) : A.Reached d s.2 := by
  induction ok with
  | start y => exact .start y
  | after prev hit y ih => exact .after ih (requested hit) y

theorem within (b : Bool) {q p : Nat} {A : Actor U R σ}
    (ok : A.Within q p) : (compile q b A).Within q (p+5) := by
  constructor
  · intro y
    exact (Nat.add_le_add_right (ok.boot y) 2).trans (by omega)
  · exact fun d s h le ↦ Nat.add_le_add_right (ok.move d s.2 (reached h) le) 5
  intro d s r h room hit y
  exact (Nat.add_le_add_right (ok.resume d s.2 r (reached h) room (requested hit) y) 4).trans
    (by omega)

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
