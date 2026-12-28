module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c : Nat) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem replay_eq (b : Nat) (S : Finset P.PK) (j : Nat) (st : Backend U Ω P)
    (l history : List P.PK) (a : Strategy U (Response U P n)) (src : D.Sourced st.1.1)
    (eq : S = FirstKey.known b (history ++
      stream c l (frames (D.derived f).game k ω w j st (adapt fill c k b l history a)))) :
    let G := (D.derived f).game
    let t := FirstKey.table fill (D.keys st.1.1.seed).sk S
    G.execute k ω w j st (adapt fill c k b l history a) = G.execute k ω w j st (replay t c l a) ∧
      frames G k ω w j st (adapt fill c k b l history a) = frames G k ω w j st (replay t c l a) := by
  induction a generalizing st j l history with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    let l' := Collect.advance c l r y.reply
    let h' := history ++ missing l (FirstKey.names k r y.reply)
    let a' := next (respond fill k b l history r y.reply)
    let xs := stream c l'
      (frames (D.derived f).game k ω w (j+r.cost) y.state (adapt fill c k b l' h' a'))
    have room : S = FirstKey.known b ((history ++ missing l (FirstKey.offered r y.reply)) ++ xs) := by
      simpa only [xs,a',h',l',y,adapt,frames,stream,← List.append_assoc] using eq
    have same := via_table fill D f k ω st r (w j) b l history xs src
    dsimp only at same
    rw [← room] at same
    have move := Collect.progress D f k ω st r (w j)
    have match_tail : S = FirstKey.known b (h' ++ xs) := by
      unfold h'
      rw [FirstKey.names_eq D f k ω st r (w j)]
      exact room
    have tail := ih _ (j+r.cost) y.state l' h' (move.sourced src) match_tail
    dsimp only at tail
    rw [move.seed] at tail
    dsimp only [a',h',l',y,resulting] at same tail
    dsimp only [adapt,replay,Game.execute,frames,resulting]
    rw [← same,tail.1,tail.2]
    exact ⟨rfl,rfl⟩

def lookup (b : Nat) (A : Veil.Player U P n) : P.PK → P.SK :=
  FirstKey.table fill (D.keys ω.1).sk (FirstKey.known b (trace c D f k ω w A))

theorem offline (b : Nat) (A : Veil.Player U P n) :
    let G := (D.derived f).game
    let B := fixedTable (lookup fill c D f k ω w b A) c A
    G.run (player fill c k b A) k w ω = G.run B k w ω ∧
      journal G k ω w (player fill c k b A) = journal G k ω w B :=
  replay_eq fill c D f k ω w b (FirstKey.known b (trace c D f k ω w A)) 0
    ((D.derived f).game.init k ω).1 [] [] (A ((D.derived f).game.init k ω).2)
    (D.empty_sourced _) (selected fill c D f k ω w A b).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
