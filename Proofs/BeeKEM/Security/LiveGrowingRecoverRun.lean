module

public import Proofs.BeeKEM.Security.LiveGrowingTargets
public import Proofs.BeeKEM.Security.SelectPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery

open IdealSecret SingleChallenge Live.Wave

variable {U Ω : Type} {P : Suite} {n k r : Nat} {a b : U} {xs : List U}
    {g d : Public.Group U P} {qs : List (Query U)}

def insertAt {α : Type} (a : α) (xs : List α) := xs.take 2 ++ a :: xs.drop 2

def requests (a b : U) (xs : List U) (r : Nat) :=
  insertAt (.compromise a) (Growing.requests a b xs r)

def log (a b : U) (xs : List U) (r : Nat) (sa sb : View) :=
  insertAt (.compromise a {1}) (Growing.log a b xs r sa sb)

def player (a b : U) (xs : List U) (r : Nat) (guess : Round.Judge U P n) :=
  Growing.play (requests a b xs r) guess

theorem mem {α : Type} {z a : α} {ys : List α} :
    z ∈ insertAt a ys ↔ z = a ∨ z ∈ ys := by
  have split : z ∈ ys ↔ z ∈ ys.take 2 ∨ z ∈ ys.drop 2 := by
    rw [← List.mem_append, List.take_append_drop]
  rw [insertAt, List.mem_append, List.mem_cons, split]
  tauto

theorem length (a b : U) (xs : List U) (r : Nat) :
    (requests a b xs r).length = cost xs.length r + 2 := by
  rw [requests, insertAt, List.length_append, List.length_cons, List.length_take,
    List.length_drop, Growing.length]
  omega

theorem bound (a b : U) (xs : List U) (r : Nat) (guess : Round.Judge U P n) :
    Game.QueryBound (player a b xs r guess) (cost xs.length r + 2) := by
  rw [← length]
  exact budget _ _

theorem starts (a b : U) (xs : List U) (r : Nat) :
    ∃ rs, Growing.requests a b xs r = .create a [] :: .update a :: rs := by
  have setupStarts : ∃ rs, Growing.setup a b xs = .create a [] :: .update a :: rs := by
    induction xs with
    | nil => exact ⟨_, rfl⟩
    | cons x xs ih =>
      obtain ⟨rs, eq⟩ := ih
      rw [Growing.setup, eq]
      exact ⟨_, rfl⟩
  obtain ⟨_, eq⟩ := setupStarts
  rw [Growing.requests, Growing.firstPhase, eq]
  exact ⟨_, rfl⟩

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)

def firstGroup (a : U) := Round.post I (Public.Group.create a (I.initial a)) a

theorem firstRun (a : U) :
    Run I k (none, ∅) [.create a [], .update a] (some (firstGroup I a), ∅)
      [.create a 0, .update a 1] :=
  Run.cons rfl rfl (update I k ∅ (Leader.create a (I.initial a)).member)

theorem firstBox (a : U) : (firstGroup I a).inbox a = ({1} : View) := by
  change (Public.Group.create a (I.initial a)).advance a a = _
  rw [Public.Group.advance, ite_eq_left rfl]
  rfl

theorem splice (r : Nat) {st : Public.State U P}
    (run : Run I k (none, ∅) (Growing.requests a b xs r) st qs) :
    Run I k (none, ∅) (requests a b xs r) st (insertAt (.compromise a {1}) qs) := by
  obtain ⟨rs, start⟩ := starts a b xs r
  let head : List (Request U) := [.create a [], .update a]
  have split : Growing.requests a b xs r = head ++ rs := start
  have left := firstRun I k a
  have leak : Run I k (some (firstGroup I a), ∅) [.compromise a]
      (some (firstGroup I a), ∅) [.compromise a {1}] :=
    ⟨rfl, by rw [← firstBox I a]; rfl⟩
  have step := run.state
  have recorded := run.log
  rw [split, feed_append, left.state] at step
  rw [split, Run.record_append, left.state, left.log] at recorded
  rw [requests, start, ← recorded]
  exact (left.append leak).append ⟨step, rfl⟩

section Finale

variable (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem projected (rs : List (Request U)) (guess : Round.Judge U P n)
    (hist : List (Response U P n)) (j : Nat) (st : Controller.State U (State U Ω P) × Nat)
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1) :
    let a := perform (fun ys ↦ .stop (guess ys)) rs hist
    project ((D.derived f).game.finish k ω w j st a).1 =
      feed (D.publicInputs ω.1) k (project st.1) rs := by
  induction rs generalizing st hist j with
  | nil => rfl
  | cons r rs ih =>
    let c := if r.cost = 0 then none else some (w j)
    let old := D.controller.source.game.call k ω st r c
    let answer := (D.derived f).game.call k ω st r c
    have progress := D.call_progress k ω st r c
    have state : answer.state = old.state := (D.derived_step f k ω st r (w j)).1
    dsimp only [perform, Game.finish]
    rw [state]
    have eq := ih (hist ++ [answer.reply]) (j+r.cost) old.state (progress.sourced src)
      (progress.seed.trans seed)
    refine eq.trans ?_
    change feed _ _ (project old.state.1) _ =
      feed _ _ (((D.publicInputs ω.1).plain k (project st.1) r).state) _
    rw [D.call_state k ω st r c src seed]

theorem final (rs : List (Request U)) (guess : Round.Judge U P n)
    {used : Finset (U × Nat)}
    (run : Run (D.publicInputs ω.1) k (none, ∅) rs (some d, used) qs) :
    let y := D.derivedFinal f (Growing.play rs guess) k w ω
    y.net = d.net ∧ y.seen = d.seen := by
  let st := ((D.derived f).game.finalState (Growing.play rs guess) k w ω).1.1
  have proj : st.project = some d := congrArg Prod.fst
    ((projected k D f ω w rs guess [((D.derived f).game.init k ω).2] 0
      ((D.derived f).game.init k ω).1 (D.empty_sourced ω.1) rfl).trans run.state)
  change (D.sample st).net = d.net ∧ (D.sample st).seen = d.seen
  rcases st with ⟨seed, _ | whole⟩
  · contradiction
  · have eq : whole.project = d := Option.some.inj proj
    rw [← eq]
    exact ⟨rfl, rfl⟩

end Finale

end Proofs.BeeKEM.Security.Live.Growing.Recovery
