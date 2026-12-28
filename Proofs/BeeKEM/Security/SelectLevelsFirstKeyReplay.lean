module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyTable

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

theorem replay_eq (b : Nat) (S : Finset P.PK) (j : Nat) (st : Backend U Ω P)
    (history : List P.PK) (a : Strategy U (Response U P n)) (src : D.Sourced st.1.1)
    (eq : S = known b (history ++
      stream (frames (D.derived f).game k ω w j st (adapt fill k b history a)))) :
    let G := (D.derived f).game
    let t := table fill (D.keys st.1.1.seed).sk S
    G.execute k ω w j st (adapt fill k b history a) = G.execute k ω w j st (replay t a) ∧
      frames G k ω w j st (adapt fill k b history a) = frames G k ω w j st (replay t a) := by
  induction a generalizing st j history with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    let h' := history ++ names k r y.reply
    let a' := next (respond fill k b history r y.reply)
    let xs := stream (frames (D.derived f).game k ω w (j+r.cost) y.state (adapt fill k b h' a'))
    have room : S = known b ((history ++ offered r y.reply) ++ xs) := by
      simpa only [xs,a',h',y,adapt,frames,stream,List.flatMap_cons,← List.append_assoc] using eq
    have same := via_table fill D f k ω st r (w j) b history xs src
    dsimp only at same
    rw [← room] at same
    have move : D.Progress st.1.1 y.state.1.1 := by
      dsimp only [y,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact D.call_progress k ω st r _
    have match_tail : S = known b (h' ++ xs) := by
      unfold h'
      rw [names_eq D f k ω st r (w j)]
      exact room
    have tail := ih _ (j+r.cost) y.state h' (move.sourced src) match_tail
    dsimp only at tail
    rw [move.seed] at tail
    dsimp only [a',h',y,resulting] at same tail
    dsimp only [adapt,replay,Game.execute,frames,resulting]
    rw [← same,tail.1,tail.2]
    exact ⟨rfl,rfl⟩

def lookup (b : Nat) (A : Veil.Player U P n) : P.PK → P.SK :=
  table fill (D.keys ω.1).sk (known b (trace D f k ω w A))

theorem offline (b : Nat) (A : Veil.Player U P n) :
    let G := (D.derived f).game
    let B := fixedTable (lookup fill D f k ω w b A) A
    G.run (player fill k b A) k w ω = G.run B k w ω ∧
      journal G k ω w (player fill k b A) = journal G k ω w B :=
  replay_eq fill D f k ω w b (known b (trace D f k ω w A)) 0 ((D.derived f).game.init k ω).1
    [] (A ((D.derived f).game.init k ω).2) (D.empty_sourced _)
      (selected fill D f k ω w A b).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
