module

public import Proofs.BeeKEM.Security.GeneralCutReceipt
public import Proofs.BeeKEM.Security.GeneralWideRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n m q h c ctr : Nat}

namespace Archive

variable [DecidableEq U] {A : Game.Player U (Response U P n)} {a : U}
  (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem Scheduled.cut (ok : Scheduled A)
    (challenge : Query.challenge a ctr c ∈ ((D.derived f).game.run A k w ω).log)
    (pos : 0 < c) : CutLog ((D.derived f).game.run A k w ω).log c := by
  rw [D.adapt_run] at challenge ⊢
  have policy := ok.adapt D f k ω.1 w
  exact .of_order (policy.received D k ω w) (policy.enroll D k ω w) challenge pos

theorem cut_never (never : Wide.NeverCompromise A) :
    CutLog ((D.derived f).game.run A k w ω).log c := by
  let game := (D.derived f).game
  have absent (j : Nat) (st : Machine U Ω P) (a : Strategy U (Response U P n))
      (ok : Wide.NoCompromise a) (x : U) (s : View) :
      Query.compromise x s ∉ (game.execute k ω w j st a).log := by
    induction a generalizing j st with
    | stop => exact fun h ↦ by contradiction
    | ask r next ih =>
      intro leak
      rcases List.mem_cons.mp leak with head | tail
      · cases r with
        | compromise u => exact ok.1 u rfl
        | _ => contradiction
      · exact ih _ _ _ (ok.2 _) tail
  exact fun x s leak ↦ (absent 0 (game.init k ω).1 _ (never (game.init k ω).2) x s leak).elim

def Policy (A : Game.Player U (Response U P n)) : Prop := Wide.NeverCompromise A ∨ Scheduled A

theorem Policy.cut (ok : Policy A)
    (challenge : Query.challenge a ctr c ∈ ((D.derived f).game.run A k w ω).log)
    (pos : 0 < c) : CutLog ((D.derived f).game.run A k w ω).log c :=
  ok.elim (cut_never D f k ω w) fun timed ↦ timed.cut D f k ω w challenge pos

end Archive

namespace Wide

variable {a : User m} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m) (i : Slot q)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω

theorem held_scheduled (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1)) (ok : Archive.Scheduled A) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ j : Slot q, i < j ∧ table ω.1 (focus j ⟨0, hh⟩) = p :=
  held_after_log hh K e f k ω w A i queries safe challenge up
    (ok.cut D f k ω w challenge (Nat.succ_pos _))

theorem held_of_policy (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1)) (ok : Archive.Policy A) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ j : Slot q, i < j ∧ table ω.1 (focus j ⟨0, hh⟩) = p :=
  held_after_log hh K e f k ω w A i queries safe challenge up
    (ok.cut D f k ω w challenge (Nat.succ_pos _))

end Wide
end Proofs.BeeKEM.Security.Live
