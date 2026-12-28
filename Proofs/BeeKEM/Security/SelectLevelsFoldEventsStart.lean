module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsWrap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Reserve (preload)
open Collect (Bag)

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (w : Nat → Bool)

theorem beginning (next : Bag P → Strategy U (Response U P n)) (xs : List U) (l : List P.PK) :
    let G := (D.derived f).game
    let st := (G.init 1 ω).1
    let bk := Collect.book (D.keys ω.1).sk
    Same (G.execute 1 ω w 0 st (Reserve.start next xs (bk l)))
      (G.execute 1 ω w 0 st (next (bk (xs.reverse.map (D.initial ω.1) ++ l)))) := by
  induction xs generalizing l with
  | nil =>
    simp only [Reserve.start,List.reverse_nil,List.map_nil,List.nil_append]
    exact Same.refl _
  | cons x xs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,Reserve.start,Game.execute]
    exact (ih (D.initial ω.1 x :: l)).omit rfl

theorem preloaded (xs : List U) (B : Bag P → Veil.Player U P n) :
    let G := (D.derived f).game
    let l := Collect.book (D.keys ω.1).sk (xs.reverse.map (D.initial ω.1))
    Same (G.run (preload xs B) 1 w ω) (G.run (B l) 1 w ω) := by
  have h := beginning D f ω w (fun l ↦ B l (((D.derived f).game.init 1 ω).2)) xs []
  simp only [List.append_nil] at h
  exact h

open Instant.Delay (idleSteps no_change pad)

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (bits : Nat → Bool)

theorem skips (j d : Nat) (st : Backend (User m) Ω P) (a : Strategy (User m) (Response (User m) P n)) :
    let G := (D.derived f).game
    Same (G.execute k ω bits j st (idleSteps a d)) (G.execute k ω bits j st a) := by
  induction d with
  | zero => exact Same.refl _
  | succ d ih =>
    obtain ⟨state,invalid,_⟩ := no_change D f k ω st
    simp only [idleSteps,Game.execute,show (Instant.Delay.skip m).cost = 0 from rfl,ite_true,Nat.add_zero,state]
    exact ih.omit (by rw [invalid]; rfl)

theorem execute (j d : Nat) (st : Backend (User m) Ω P) (a : Strategy (User m) (Response (User m) P n)) :
    let G := (D.derived f).game
    Same (G.execute k ω bits j st (pad d a)) (G.execute k ω bits j st a) := by
  induction a generalizing j d st with
  | stop => exact Same.refl _
  | ask r next ih =>
    rw [pad]
    split
    · exact skips D f k ω bits j d st _
    simp only [Game.execute]
    exact Same.record (ih _ _ _ _) rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
