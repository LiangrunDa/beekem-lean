module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptRestore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

open Instant (pending)

theorem compare (p : Instant.Rule U) (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (j : Nat) (st : Backend U Ω P)
    (s : Strategy U (Packet U P n)) (src : D.Sourced st.1.1) :
    let G := (D.derived f).game
    Same (G.execute 1 ω w j st (deliver p (D.keys st.1.1.seed).sk s))
      (G.execute 1 ω w j st (restore p s)) := by
  induction s generalizing j st with
  | stop => exact ⟨rfl,fun _ _ ↦ Iff.rfl,fun _ _ _ ↦ Iff.rfl,rfl⟩
  | ask r next ih =>
    let t := clean r
    let a := (D.derived f).game.call 1 ω st t (resulting t (w j))
    have move := Collect.progress D f 1 ω st t (w j)
    have step (l : Bag P) := ih (a.reply,l) (j+t.cost) a.state (move.sourced src)
    dsimp only [a] at step
    rw [move.seed] at step
    dsimp only
    rw [deliver,restore]
    dsimp only [Game.execute]
    apply Same.record
    cases due : pending p (clean r)
        ((D.derived f).game.call 1 ω st (clean r)
          (if (clean r).cost = 0 then none else some (w j))).reply with
    | none =>
      rw [withheld p _ due]
      exact step []
    | some x =>
      have eq := passed p D f ω st t (w j) src x due
      dsimp only [t,resulting] at eq
      rw [eq,Game.execute]
      apply Same.drop
      exact step _

theorem replayed (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (p : Instant.Rule (User m)) (A : Player (User m) P n) :
    Instant.Accept p (run D f p A w ω) ↔
      Game.Accept 1 true ((D.derived f).game.run (replay p A) 1 w ω) := by
  apply Iff.trans _ (Instant.preloaded D f ω w
    (p := p) (B := body p A) (fun _ _ ↦ forced p _)).symm
  let G := (D.derived f).game
  exact (compare p D f ω w 0 (G.init 1 ω).1
    (A ((G.init 1 ω).2,(Instant.initial D ω.1).reverse)) (D.empty_sourced _)).accept

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
