module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsLeast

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

open Reserve
variable [DecidableEq U] {α : Type} [Policy U α]

open Collect (masked Context progress one certify)

variable (fill : P.SK) (d : α) (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem collect_sim (pos : 0 < k) (j : Nat) (st : Backend U Ω P) (v : Observe.State U)
    (l : List P.PK) (a : Strategy U (Response U P n)) (ctx : Context D ω.1 st.1.1 v) :
    let G := (D.derived f).game
    let B := gather d fill (Collect.book (D.keys st.1.1.seed).sk l) a
    Same (G.execute k ω w j st (Narrow.adapt fill 0 1 v B))
      (G.execute k ω w j st (adapt d fill l a)) := by
  induction a generalizing j st v l with
  | stop => exact .refl _
  | ask r next ih =>
    let ans := (D.derived f).game.call k ω st r (resulting r (w j))
    let z := (Observe.step v r).value
    let a := next (masked fill l r ans.reply)
    have move := progress D f k ω st r (w j)
    have after := ctx.step (ω := ω) (st := st) f k r (w j)
    have eq := one fill 0 D f k ω st v r (w j) l ctx.fits.sourced
    dsimp only [resulting] at eq
    dsimp only [Narrow.adapt,gather,adapt,Game.execute]
    rw [same_probe,eq,advance]
    cases act : probe d r ans.reply with
    | none =>
      have later := ih (masked fill l r ans.reply) (j+r.cost) ans.state z l after
      dsimp only at later
      rw [move.seed] at later
      dsimp only [ans,resulting] at act
      rw [act]
      exact later.record rfl
    | some pair =>
      rcases pair with ⟨x,p⟩
      obtain ⟨yes,_⟩ := (actual_probe (D := D) (f := f) (k := k) (ω := ω) (st := st)
        d r (w j) x p).mp act
      obtain ⟨_,_,_,_,save⟩ :=
        certify (ω := ω) (st := st) ctx pos f r (w j) fill l yes
      let z' := (Observe.step z (.compromise x)).value
      have nextCtx : Context D ω.1 ans.state.1.1 z' :=
        after.extra (st := ans.state) (ω := ω) f k x
      have later := ih (masked fill l r ans.reply) (j+r.cost) ans.state z' (p::l) nextCtx
      let leak := (D.derived f).game.call k ω ans.state (.compromise x)
        (resulting (.compromise x) (w (j+r.cost)))
      have done := later.omit (f := .compromise x) (o := leak) rfl
      rw [← save,move.seed] at done
      dsimp only [ans,resulting] at act
      rw [act]
      exact done.record rfl

theorem collected (pos : 0 < k) (l : List P.PK) (A : Veil.Player U P n) :
    let G := (D.derived f).game
    Same (G.run (Narrow.player fill 0 1 (collect d fill (Collect.book (D.keys ω.1).sk l) A)) k w ω)
      (G.run (player d fill l A) k w ω) :=
  collect_sim fill d D f k ω w pos 0 ((D.derived f).game.init k ω).1 Observe.start l
    (A ((D.derived f).game.init k ω).2) ⟨Observe.fits_start _ _,fun _ _ _ h ↦ nomatch h⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
