module

public import Proofs.BeeKEM.Security.SelectLevelsReserveSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}
variable {α : Type} [Policy U α]

open Collect (masked Context progress one preserved certify)

variable (fill : P.SK) (d : α) (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem simulate (pos : 0 < k) (j : Nat) (st : Backend U Ω P) (v : Observe.State U)
    (l : List P.PK) (a : Strategy U (Response U P n)) (ctx : Context D ω.1 st.1.1 v) :
    let G := (D.derived f).game
    let B := gather d fill (Collect.book (D.keys st.1.1.seed).sk l) a
    Aligned d (G.execute k ω w j st (Narrow.adapt fill 0 1 v B))
      (G.execute k ω w j st (adapt d fill l a)) := by
  induction a generalizing j st v l with
  | stop => exact ⟨rfl,⟨fun _ _ ↦ .rfl,fun _ _ _ h ↦ h,fun _ _ h ↦ .inl h⟩,rfl⟩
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
      exact later.record
    | some pair =>
      rcases pair with ⟨x,p⟩
      obtain ⟨yes,free⟩ := (actual_probe (D := D) (f := f) (k := k) (ω := ω) (st := st)
        d r (w j) x p).mp act
      obtain ⟨rec,lt,mem,view,save⟩ :=
        certify (ω := ω) (st := st) ctx pos f r (w j) fill l yes
      let z' := (Observe.step z (.compromise x)).value
      have nextCtx : Context D ω.1 ans.state.1.1 z' :=
        after.extra (st := ans.state) (ω := ω) f k x
      have later := ih (masked fill l r ans.reply) (j+r.cost) ans.state z' (p::l) nextCtx
      have fixed := preserved D f k ω w ans.state (j+r.cost)
        (Narrow.adapt fill 0 1 z' (gather d fill (Collect.book (D.keys ans.state.1.1.seed).sk (p::l)) a)) mem
      let leak := (D.derived f).game.call k ω ans.state (.compromise x)
        (resulting (.compromise x) (w (j+r.cost)))
      have done := later.insert leak rec ⟨lt,free⟩ (view.trans fixed.symm)
      rw [← save,move.seed] at done
      dsimp only [ans,resulting] at act
      rw [act]
      exact done

theorem actual (pos : 0 < k) (l : List P.PK) (A : Veil.Player U P n) :
    let G := (D.derived f).game
    Aligned d (G.run (Narrow.player fill 0 1 (collect d fill (Collect.book (D.keys ω.1).sk l) A)) k w ω)
      (G.run (player d fill l A) k w ω) :=
  simulate fill d D f k ω w pos 0 ((D.derived f).game.init k ω).1 Observe.start l
    (A ((D.derived f).game.init k ω).2) ⟨Observe.fits_start _ _,fun _ _ _ h ↦ nomatch h⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
