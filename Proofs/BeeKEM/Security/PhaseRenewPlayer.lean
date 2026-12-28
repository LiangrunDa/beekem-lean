module

public import Proofs.BeeKEM.Security.PhaseRenewStep
public import Proofs.BeeKEM.Security.RawIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Diary

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n k q : Nat}

abbrev Test (U : Type) := DAG → List (Query U) → Bool → Bool

variable [DecidableEq U]
variable (test : Test U)

def follow (B : Book U) (rs : List (Query U)) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop (test B.dag rs.reverse b)
  | .ask r next => .ask r fun y ↦ follow (advance B y) (observe B r y :: rs) (next y)

def player (A : Game.Player U (Response U P n)) : Game.Player U (Response U P n) :=
  fun hello ↦ follow test (empty U) [] (A hello)

theorem within {a : Strategy U (Response U P n)} (B : Book U) (rs : List (Query U))
    (ok : a.Within q) : (follow test B rs a).Within q := by
  induction a generalizing q B rs with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q => exact fun z ↦ ih z _ _ (ok z)

theorem bound {A : Game.Player U (Response U P n)} (ok : Game.QueryBound A q) :
    Game.QueryBound (player test A) q :=
  fun z ↦ within test _ _ (ok z)

def close (rs : List (Query U)) (t : Transcript U) :=
  {t with guess := test t.dag (rs.reverse ++ t.log) t.guess}

omit [DecidableEq U] in
theorem close_record {S R : Type} (rs : List (Query U)) (r : Request U) (v : Answer S R)
    (t : Transcript U) :
    (close test (r.record v :: rs) t).record r v = close test rs (t.record r v) := by
  simp [close,Transcript.record]

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem execute (j : Nat) (st : Machine U Ω P) (rs : List (Query U)) (a : Strategy U (Response U P n)) :
    let G := (D.derived f).game
    let p := follow test (book st.1.1) rs a
    G.execute k ω w j st p = close test rs (G.execute k ω w j st a) ∧
      G.finish k ω w j st p = G.finish k ω w j st a := by
  induction a generalizing j st rs with
  | stop b =>
    have dag : (book st.1.1).dag = (D.derived f).game.graph st := book_dag D _
    dsimp only [follow,Game.execute,Game.finish,close]
    rw [dag,List.append_nil]
    exact ⟨rfl,rfl⟩
  | ask r next ih =>
    let v := (D.derived f).game.call k ω st r (if r.cost = 0 then none else some (w j))
    obtain ⟨state,log⟩ := step D k r f ω st (w j)
    obtain ⟨run,fin⟩ := ih v.reply (j+r.cost) v.state (r.record v :: rs)
    dsimp only [follow,Game.execute,Game.finish]
    rw [state,log,run,fin,close_record]
    exact ⟨rfl,rfl⟩

variable (A : Game.Player U (Response U P n))

theorem run :
    let G := (D.derived f).game
    let t := G.run A k w ω
    G.run (player test A) k w ω = {t with guess := test t.dag t.log t.guess} :=
  (execute test D f k w ω 0 ((D.derived f).game.init k ω).1 []
    (A ((D.derived f).game.init k ω).2)).1

theorem final :
    let G := (D.derived f).game
    G.finalState (player test A) k w ω = G.finalState A k w ω :=
  (execute test D f k w ω 0 ((D.derived f).game.init k ω).1 []
    (A ((D.derived f).game.init k ω).2)).2

theorem run_original :
    let G := D.controller.source.game
    let t := G.run A k w ω
    G.run (player test A) k w ω = {t with guess := test t.dag t.log t.guess} := by
  rw [← D.original]
  exact run test D Data.unchanged k w ω A

theorem final_original :
    let G := D.controller.source.game
    G.finalState (player test A) k w ω = G.finalState A k w ω := by
  rw [← D.original]
  exact final test D Data.unchanged k w ω A

end Diary
end Proofs.BeeKEM.Security.Live.Phase
