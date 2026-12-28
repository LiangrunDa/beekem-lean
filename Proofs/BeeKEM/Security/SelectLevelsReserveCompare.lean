module

public import Proofs.BeeKEM.Security.SelectLevelsReserveTop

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

open Collect (Bag Context learn)

variable (fill : P.SK) (d : α) (D : Data U Ω P n)
    (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem compare (j u : Nat) (st : Backend U Ω P) (v : Observe.State U)
    (l : Bag P) (a : Strategy U (Response U P n)) (ctx : Context D ω.1 st.1.1 v) :
    let G := (D.derived f).game
    G.execute k ω w j st (Redact.adapt fill (Narrow.top U 1) u (gather d fill l a)) =
      G.execute k ω w j st (Narrow.adapt fill 0 1 v (gather d fill l a)) := by
  induction a generalizing j u st v l with
  | stop => rfl
  | ask r next ih =>
    let ans := (D.derived f).game.call k ω st r (resulting r (w j))
    let z := (Observe.step v r).value
    have after := ctx.step (ω := ω) (st := st) f k r (w j)
    dsimp only [Redact.adapt,Narrow.adapt,gather,Game.execute]
    rw [top_probe,same_probe,top_keys,Collect.same_keys]
    cases act : probe d r ans.reply with
    | none =>
      have later := ih (FirstKey.answer (Collect.cached fill l) r ans.reply)
        (j+r.cost) (u+1) ans.state z l after
      dsimp only [ans,resulting] at act
      rw [act]
      exact congrArg (fun t : Transcript U ↦ t.record r ans) later
    | some pair =>
      rcases pair with ⟨x,p⟩
      have eq := immediate_reply (ω := ω) (st := st) fill d ctx f r (w j) (u+1) act
      let z' := (Observe.step z (.compromise x)).value
      have nextCtx : Context D ω.1 ans.state.1.1 z' :=
        after.extra (st := ans.state) (ω := ω) f k x
      dsimp only [ans,resulting] at act
      rw [act]
      dsimp only [Redact.adapt,Narrow.adapt,Game.execute]
      have step (l' : Bag P) := ih (FirstKey.answer (Collect.cached fill l) r ans.reply)
        (j+r.cost) (u+1+1) ans.state z' l' nextCtx
      dsimp only [resulting] at eq
      erw [eq,step]
      rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
