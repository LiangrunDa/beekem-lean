module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyReply

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
  (ω : Coins Ω (Bits n)) (w : Nat → Bool)

open Finset
variable {b : Nat}

theorem unchanged (st : Backend U Ω P) (j : Nat) (history : List P.PK)
    (a : Strategy U (Response U P n))
    (room : (history.toFinset ∪ disclosed (frames (D.derived f).game k ω w j st a)).card ≤ b) :
    (D.derived f).game.execute k ω w j st (adapt fill k b history a) =
      (D.derived f).game.execute k ω w j st a ∧
    frames (D.derived f).game k ω w j st (adapt fill k b history a) =
      frames (D.derived f).game k ω w j st a := by
  induction a generalizing st j history with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    let ks := history ++ offered r y.reply
    have room' : (ks.toFinset ∪
        disclosed (frames (D.derived f).game k ω w (j+r.cost) y.state (next y.reply))).card ≤ b := by
      simpa only [ks,y,frames,disclosed,List.flatMap_cons,List.toFinset_append,union_assoc] using room
    have ok := reply fill D f k ω st r (w j) history b
      ((card_le_card subset_union_left).trans room')
    have eq := names_eq D f k ω st r (w j)
    have tail := ih y.reply y.state (j+r.cost) ks room'
    dsimp only [ks,y,resulting] at eq ok tail
    simp only [adapt,Game.execute,frames,resulting,ok,eq,tail.1,tail.2,true_and]

theorem saturated (A : Veil.Player U P n)
    (room : (disclosed (journal (D.derived f).game k ω w A)).card ≤ b) :
    (D.derived f).game.run (player fill k b A) k w ω = (D.derived f).game.run A k w ω ∧
    journal (D.derived f).game k ω w (player fill k b A) = journal (D.derived f).game k ω w A :=
  unchanged fill D f k ω w _ 0 [] _ (by simpa only [journal,List.toFinset_nil,empty_union] using room)

theorem enough {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    (disclosed (journal (D.derived f).game k ω w A)).card ≤ q := by
  apply (bound D f k ω w A).trans
  have len := lim.length (D.derived f).game k w ω
  rwa [← journal_log,List.length_map] at len

theorem finish {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    (D.derived f).game.run (player fill k q A) k w ω = (D.derived f).game.run A k w ω :=
  (saturated fill D f k ω w A (enough D f k ω w lim)).1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
