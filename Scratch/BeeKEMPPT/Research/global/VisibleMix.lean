import Proofs.BeeKEM.PPT.Frontier.TallyEndpoints

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.VisibleMix

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open IdealSecret SingleChallenge Batch.Path Agreement
open Select.Meter (Actor)
open Copies

variable {P : Suite} {M Q H N : Nat} {τ : Type}

def localSnapshot (d : Nat) (v : Bank P M Q) (x : User M)
    (s : Snapshot (User M) P) : Snapshot (User M) P :=
  {s with held := s.held.map fun y ↦
    let c := Copies.label Q x s y.1
    if (finSumFinEquiv c).val < d then (y.1, v c) else y}

def localReply (d : Nat) (v : Bank P M Q) :
    Request (User M) → Response (User M) P N → Response (User M) P N
  | .compromise x, .inl (.snapshot s) => .inl (.snapshot (localSnapshot d v x s))
  | _, y => y

def listen (d : Nat) (v : Bank P M Q) :
    Strategy (User M) (Response (User M) P N) → Strategy (User M) (Response (User M) P N)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ listen d v (next (localReply d v r y))

theorem snapshot_mix (d : Nat) (u v : Bank P M Q) (x : User M) (s : Snapshot (User M) P) :
    localSnapshot d v x (reissue u x s) = reissue (mix d u v) x s := by
  simp only [localSnapshot, reissue, List.map_map, Function.comp_def, mix]
  congr 1
  apply List.map_congr_left
  intro y _
  let c := Copies.label Q x s y.1
  change (if (finSumFinEquiv c).val < d then (y.1, v c) else (y.1, u c)) =
    (y.1, if (finSumFinEquiv c).val < d then v c else u c)
  split <;> rfl

theorem reply_mix (d : Nat) (u v : Bank P M Q) (r : Request (User M))
    (y : Response (User M) P N) :
    localReply d v r (reply u r y) = reply (mix d u v) r y := by
  cases r <;> try rfl
  rcases y with (_|_|_|_|_|⟨_⟩) | _ <;> try rfl
  simp only [reply, localReply, snapshot_mix]

theorem listen_mix (d : Nat) (u v : Bank P M Q)
    (s : Strategy (User M) (Response (User M) P N)) :
    adapt u (listen d v s) = adapt (mix d u v) s := by
  induction s with
  | stop => rfl
  | ask r next ih =>
    simp only [listen, adapt, ih, reply_mix]

variable {hh : 0 < H} {K : Keys P} {e : P.SK ↪ Bits N} {f : Transform (Draw P M Q H) N}

local notation "D" => generate M Q H hh K e
local notation "G" => Source.game (Data.derived (generate M Q H hh K e) f)

def visible (d : Nat) (v : Bank P M Q) (A : Player P N M) : Player P N M :=
  fun y ↦ listen d v (A y)

theorem run (d : Nat) (v : Bank P M Q) (A : Player P N M)
    (k : Nat) (ω : Coins (Draw P M Q H) (Bits N)) (w : Nat → Bool)
    (valid : Wide.Valid K ω.1) :
    (G).run (player (mix d (bank hh ω.1) v) A) k w ω = (G).run (visible d v A) k w ω := by
  have h := mapped_execute (f := f) (k := k) ω w 0 (st := ((G).init k ω).1)
    ((D).empty_sourced _) valid (listen d v (A ((G).init k ω).2))
  rw [listen_mix] at h
  exact h

theorem hidden_iff (d : Nat) (v : Bank P M Q) (fill : P.SK)
    (C : Actor (User M) (Response (User M) P N) τ)
    (k : Nat) (ω : Coins (Draw P M Q H) (Bits N)) (w : Nat → Bool)
    (valid : Wide.Valid K ω.1) :
    Game.Accept k true ((G).run (hidden (mix d (bank hh ω.1) v) C fill k) k w ω) ↔
    Game.Accept k true ((G).run (visible d v (C.player (Q+1))) k w ω) := by
  rw [Copies.score, run d v _ k ω w valid]

#print axioms hidden_iff

section

open Classical
variable {U Ω S R : Type} (game : Game U Ω S R)
  (k : Nat) (ω : Ω) (w : Nat → Bool)

def agrees (a b : Game.Player U R) : Prop :=
  let start := game.init k ω
  let t := Paths.trace game k ω w 0 start.1 (a start.2)
  Paths.Follows (b start.2) t.1 t.2

theorem agrees_symm (a b : Game.Player U R) :
    agrees game k ω w a b ↔ agrees game k ω w b a := by
  simp only [agrees, ← Paths.trace_iff]
  exact eq_comm

theorem agree_run {a b : Game.Player U R} (same : agrees game k ω w a b) :
    game.run b k w ω = game.run a k w ω :=
  (Paths.trace_agree game k ω w 0 (game.init k ω).1
    (a (game.init k ω).2) (b (game.init k ω).2) same).2

noncomputable def indicator (p : Prop) : ℝ := if p then 1 else 0

theorem support (a b : Game.Player U R) :
    indicator (Game.Accept k true (game.run a k w ω)) -
      indicator (Game.Accept k true (game.run b k w ω)) =
    indicator (Game.Accept k true (game.run a k w ω) ∧ ¬agrees game k ω w a b) -
      indicator (Game.Accept k true (game.run b k w ω) ∧ ¬agrees game k ω w b a) := by
  rw [agrees_symm game k ω w b a]
  by_cases h : agrees game k ω w a b
  · rw [agree_run game k ω w h]
    simp
  simp [h]

end

open Classical in
theorem localized (d g : Nat) (v : Bank P M Q) (fill : P.SK)
    (C : Actor (User M) (Response (User M) P N) τ)
    (k : Nat) (ω : Coins (Draw P M Q H) (Bits N)) (w : Nat → Bool)
    (valid : Wide.Valid K ω.1) :
    let X := fun i ↦ hidden (mix i (bank hh ω.1) v) C fill k
    let A := fun i ↦ visible i v (C.player (Q+1))
    indicator (Game.Accept k true ((G).run (X d) k w ω)) -
      indicator (Game.Accept k true ((G).run (X g) k w ω)) =
    indicator (Game.Accept k true ((G).run (A d) k w ω) ∧
        ¬agrees (G) k ω w (A d) (A g)) -
      indicator (Game.Accept k true ((G).run (A g) k w ω) ∧
        ¬agrees (G) k ω w (A g) (A d)) := by
  dsimp only
  rw [hidden_iff d v fill C k ω w valid, hidden_iff g v fill C k ω w valid]
  exact support (G) k ω w _ _

#print axioms localized

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.VisibleMix
