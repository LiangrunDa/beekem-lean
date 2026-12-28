module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysSize

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (i : Slot q)

theorem size_execute (j : Nat) (st : Backend (User m) Ω P)
    (v t : Observe.State (User m)) (a : Strategy (User m) (Response (User m) P n))
    (ok : Observe.Fits D ω.1 st.1.1 v v.log) (eq : Match t v) {g : DAG}
    (log : let G := (D.derived f).game
           let b := rewriteReplies fill (i.val+1) v a
           Roster.Aligned (D.sample (G.finish k ω w j st b).1.1) g
             (v.log ++ (G.execute k ω w j st b).log)) :
    let G := (D.derived f).game
    G.execute k ω w j st (adapt fill (allow k i) t a) =
      G.execute k ω w j st (rewriteReplies fill (i.val+1) v a) := by
  induction a generalizing j st v t with
  | stop => rfl
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    rw [rewriteReplies] at log
    have reply := bySize_eq fill f k ω w D i j st v t ok eq r _ log
    have step := ok.step (st := st) f k r (w j)
    have fit : Observe.Fits D ω.1 y.state.1.1 (Observe.step v r).value
        (Observe.step v r).value.log := ⟨step.sourced,step.original,step.shadow,rfl⟩
    have tail := ih (bySize fill (i.val+1) v r y.reply) (j+r.cost) y.state _ _
      fit (eq.advance (allow k i) r)
      (by dsimp only; rw [step.log,List.append_assoc,List.singleton_append]; exact log)
    dsimp only [y,resulting] at reply tail
    dsimp only [adapt,rewriteReplies,Game.execute,resulting]
    rw [reply,tail]

theorem size_run (A : Player (User m) P n) :
    (D.derived f).game.run (player fill (allow k i) A) k w ω =
      (D.derived f).game.run (sanitize fill (i.val+1) A) k w ω :=
  size_execute fill D f k ω w i 0 ((D.derived f).game.init k ω).1
    Observe.start Observe.start (A ((D.derived f).game.init k ω).2)
    (Observe.fits_start D ω.1) ⟨rfl,rfl,rfl⟩
      (Roster.aligned_derived D k ω w (sanitize fill (i.val+1) A) f)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
