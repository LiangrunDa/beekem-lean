module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Script

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Agreement

variable {U R Ω : Type} [DecidableEq U] {k : Nat}

def play (b : Bool) : List (Request U) → Strategy U R
  | [] => .stop b
  | r :: rs => .ask r fun _ ↦ play b rs

omit [DecidableEq U] in
theorem bound (b : Bool) (rs : List (Request U)) :
    (play (R := R) b rs).Within rs.length := by
  induction rs with
  | nil => trivial
  | cons r rs ih => exact fun _ ↦ ih

omit [DecidableEq U] in
theorem guess {Y : Type} (G : Game U Ω Y R) (k : Nat) (ω : Ω) (w : Nat → Bool)
    (b : Bool) (rs : List (Request U)) (j : Nat) (st : Y) :
    (G.execute k ω w j st (play b rs)).guess = b := by
  induction rs generalizing j st with
  | nil => rfl
  | cons r rs ih =>
    simp only [play,Game.execute,Transcript.record,ih]

theorem requests (G : Machine U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (b : Bool) (rs : List (Request U)) (j : Nat) (st : Backend U Ω P) :
    (frames G k ω w j st (play b rs)).map Frame.request = rs := by
  induction rs generalizing j st with
  | nil => rfl
  | cons r rs ih => simp only [play,Agreement.frames,List.map,ih]

def output (rs : List (Request U)) (b : Bool) : Transcript U :=
  let v := (Observe.run Observe.start rs).value
  ⟨v.dag,v.log,b,false⟩

theorem replay (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (rs : List (Request U)) (b : Bool) :
    Public.visible ((D.derived f).game.run (fun _ ↦ play b rs) k w ω) = output rs b := by
  let G := (D.derived f).game
  let B : Game.Player U (Response U P n) := fun _ ↦ play b rs
  have eq : (journal G k ω w B).map Frame.request = rs :=
    requests _ _ _ _ _ _ _ _
  have ok := Observe.observes D f k ω w B
  dsimp only at ok
  rw [eq] at ok
  symm
  exact Public.visible_eq ⟨ok.2,ok.1,(guess G k ω w b rs 0 (G.init k ω).1).symm⟩ rfl

theorem extract (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (B : Game.Player U (Response U P n)) :
    let tr := (D.derived f).game.run B k w ω
    ∃ rs : List (Request U), rs.length = tr.log.length ∧
      Public.visible tr = output rs tr.guess := by
  let G := (D.derived f).game
  let rs := (journal G k ω w B).map Frame.request
  have log : (journal G k ω w B).map Frame.log = (G.run B k w ω).log := journal_log
  have ok := Observe.observes D f k ω w B
  refine ⟨rs,?_,?_⟩
  · change rs.length = (G.run B k w ω).log.length
    simp only [rs,← log,List.length_map]
  symm
  exact Public.visible_eq ⟨ok.2,ok.1,rfl⟩ rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Script
