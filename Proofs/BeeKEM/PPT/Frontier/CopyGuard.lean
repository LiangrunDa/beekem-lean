module

public import Proofs.BeeKEM.PPT.Frontier.CopyActor
public import Proofs.BeeKEM.PPT.Frontier.CopyReal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

variable {M Q H N : Nat} {P : Suite} {τ : Type}
    (u : Bank P M Q) (C : Actor (User M) (Response (User M) P N) τ)

def hidden (fill : P.SK) (k : Nat) := (ClientView.adapt fill k (actor u C)).player (Q+1)

theorem hidden_eq (fill : P.SK) (k : Nat) :
    hidden u C fill k = Veil.guard (Veil.quiet _) k
      (Redact.overlay fill k ((actor u C).player (Q+1))) := by
  rw [hidden,ClientView.adapt,Veil.code,Redact.code]

theorem silent (fill : P.SK) (k : Nat) :
    Wide.NeverCompromise (hidden u C fill k) := by
  rw [hidden_eq]
  exact Veil.never _

theorem bound (fill : P.SK) (k : Nat) : Game.QueryBound (hidden u C fill k) (Q+1) :=
  Actor.queryBound _ _

theorem score {Ω : Type} (D : Data (User M) Ω P N) (f : Transform Ω N)
    (k : Nat) (fill : P.SK) (ω : Coins Ω (Bits N)) (w : Nat → Bool) :
    Game.Accept k true ((D.derived f).game.run (hidden u C fill k) k w ω) ↔
    Game.Accept k true ((D.derived f).game.run (player u (C.player (Q+1))) k w ω) := by
  rw [hidden_eq,Veil.score,(Redact.actual fill k _ D f ω w _).1,
    (only u C (Q+1)).independent fill _,realize]

section
variable {hh : 0 < H} {K : Keys P} {e : P.SK ↪ Bits N} {k : Nat}
    {st : Backend (User M) (Draw P M Q H) P} {f : Transform (Draw P M Q H) N}

local notation "D" => generate M Q H hh K e
local notation "G" => Source.game (Data.derived (generate M Q H hh K e) f)

theorem mapped_execute (ω : Coins (Draw P M Q H) (Bits N)) (w : Nat → Bool)
    (j : Nat) (src : (D).Sourced st.1.1) (valid : Wide.Valid K st.1.1.seed)
    (s : Strategy (User M) (Response (User M) P N)) :
    (G).execute k ω w j st (adapt (bank hh st.1.1.seed) s) =
      (G).execute k ω w j st s := by
  induction s generalizing j st with
  | stop => rfl
  | ask r next ih =>
    let ans := (G).call k ω st r (resulting r (w j))
    have move : (D).Progress st.1.1 ans.state.1.1 := by
      dsimp only [ans,resulting]
      rw [((D).derived_step f k ω st r (w j)).1]
      exact (D).call_progress k ω st r _
    have eq : reply (bank hh st.1.1.seed) r ans.reply = ans.reply := by
      cases r with
      | compromise x =>
        exact congrArg (fun v ↦ Sum.inl (Reply.snapshot v)) (reissue_real src valid k x)
      | _ => rfl
    have valid' : Wide.Valid K ans.state.1.1.seed := move.seed.symm ▸ valid
    have tail := ih ans.reply (j+r.cost) (move.sourced src) valid'
    rw [move.seed] at tail
    simp only [adapt,Game.execute]
    exact (congrArg (fun y ↦ ((G).execute k ω w (j+r.cost) ans.state
      (adapt (bank hh st.1.1.seed) (next y))).record r ans) eq).trans (congrArg
        (fun t ↦ t.record r ans) tail)

theorem mapped_run (C : Actor (User M) (Response (User M) P N) τ)
    (k : Nat) (ω : Coins (Draw P M Q H) (Bits N)) (w : Nat → Bool)
    (valid : Wide.Valid K ω.1) :
    (G).run (player (bank hh ω.1) (C.player (Q+1))) k w ω =
      (G).run (C.player (Q+1)) k w ω :=
  mapped_execute (k := k) ω w 0 (st := ((G).init k ω).1) ((D).empty_sourced _) valid _

end

variable {hh : 0 < H} {K : Keys P} {e : P.SK ↪ Bits N} {k : Nat}
    {st : Backend (User M) (Draw P M Q H) P}

local notation "D" => generate M Q H hh K e
local notation "G" => Source.game (Data.derived (generate M Q H hh K e) Data.unchanged)

theorem honest_execute (ω : Coins (Draw P M Q H) (Bits N)) (w : Nat → Bool)
    (j : Nat) (src : (D).Sourced st.1.1) (valid : Wide.Valid K st.1.1.seed)
    (s : Strategy (User M) (Response (User M) P N)) :
    (G).execute k ω w j st (adapt (bank hh st.1.1.seed) s) =
      (G).execute k ω w j st s :=
  mapped_execute ω w j src valid s

theorem honest_run (C : Actor (User M) (Response (User M) P N) τ)
    (k : Nat) (ω : Coins (Draw P M Q H) (Bits N)) (w : Nat → Bool)
    (valid : Wide.Valid K ω.1) :
    (G).run (player (bank hh ω.1) (C.player (Q+1))) k w ω =
      (G).run (C.player (Q+1)) k w ω :=
  honest_execute (k := k) ω w 0 (st := ((G).init k ω).1) ((D).empty_sourced _) valid _

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
