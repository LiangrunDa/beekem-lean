import Scratch.BeeKEMPPT.Research.matrix.OriginalBefore
import Proofs.BeeKEM.Security.GeneralWideClosure

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide SingleChallenge

variable {U R Ω : Type} {P : Suite} {n : ℕ}

def force : List (Request U) → Strategy U R
  | [] => .stop false
  | r :: rs => .ask r (fun _ ↦ force rs)

theorem force_bound {rs : List (Request U)} {k : ℕ} (h : rs.length ≤ k) :
    (force (R := R) rs).Within k := by
  induction rs generalizing k with
  | nil => cases k <;> trivial
  | cons r rs ih =>
    cases k with
    | zero => simp at h
    | succ k => exact fun _ ↦ ih (Nat.le_of_succ_le_succ h)

variable [DecidableEq U] (I : Public.Inputs U P) (k : ℕ)

def feed (s : Public.State U P) (rs : List (Request U)) :=
  rs.foldl (fun a r ↦ (I.plain k a r).state) s

theorem open_from_forced {s : Public.State U P} {roots : Public.Root U P → Prop}
    {a : Strategy U (Controller.Reply n (Reply U P))} {d : ℕ} (bounded : a.Within d)
    (all : ∀ rs, rs.length ≤ d → Public.Covered (feed I k s rs).1 roots) :
    I.FollowsOpen k roots (fun _ _ ↦ True) s a := by
  induction a generalizing s d with
  | stop => trivial
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      refine ⟨?_, fun y ↦ ih y (bounded y) fun rs len ↦ all (r :: rs) (Nat.succ_le_succ len)⟩
      have current : Public.Covered (I.plain k s r).state.1 roots :=
        all [r] (Nat.succ_le_succ (Nat.zero_le _))
      cases r with
      | compromise => exact fun _ _ ↦ trivial
      | update x =>
        cases eq : s.1 with
        | none => trivial
        | some g =>
          intro valid
          simp only [Public.Inputs.plain, eq, Public.Inputs.process, valid, ↓reduceIte,
            Public.Group.issue, Public.covered_some_iff, Public.Group.tracks_publish_iff] at current
          exact current.2
      | _ => cases s.1 <;> trivial

variable (D : Data U Ω P n) (ω : SingleChallenge.Coins Ω (Bits n)) (w : ℕ → Bool)

theorem forced_finish (j : ℕ) (st : Controller.State U (State U Ω P) × ℕ)
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1) (rs : List (Request U)) :
    feed (D.publicInputs ω.1) k (Live.project st.1) rs =
      Live.project (D.controller.source.game.finish k ω w j st (force rs)).1 := by
  induction rs generalizing st j with
  | nil => rfl
  | cons r rs ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have progress := D.call_progress k ω st r v
    rw [show feed (D.publicInputs ω.1) k (Live.project st.1) (r :: rs) =
      feed (D.publicInputs ω.1) k ((D.publicInputs ω.1).plain k (Live.project st.1) r).state rs from rfl,
      D.call_state k ω st r v src seed]
    exact ih (j+r.cost) ans.state (progress.sourced src) (progress.seed.trans seed)

def Static (v : BeeKEM.Sample U P) (roots : Public.Root U P → Prop) :=
  ∀ j ∈ v.seen, v.net.isUpdate j = true →
    roots ⟨(v.ops j).author,j,v.net.materialize (v.net.dag.past j)⟩

theorem static_covered {s : State U Ω P} {roots : Public.Root U P → Prop}
    (all : Static (D.sample s) roots) :
    Public.Covered s.project roots := by
  rcases s with ⟨_, _ | g⟩
  · exact Public.covered_none _
  · exact Public.Covered.of_some all

theorem forced_open {d : ℕ} {A : Game.Player U (Controller.Reply n (Reply U P))}
    {roots : Public.Root U P → Prop} (queries : Game.QueryBound A d)
    (all : ∀ B, Game.QueryBound B d → Static (D.controller.final B k w ω) roots) :
    (D.publicInputs ω.1).OpenMulti k A roots (fun _ _ ↦ True) := by
  refine open_from_forced _ _ (queries _) fun rs len ↦ ?_
  let G := D.controller.source.game
  let B : Game.Player U (Controller.Reply n (Reply U P)) := fun _ ↦ force rs
  have bound : Game.QueryBound B d := fun _ ↦ force_bound len
  have input := forced_finish k D ω w 0 (G.init k ω).1 (D.empty_sourced ω.1) rfl rs
  have good := static_covered D (s := (G.finalState B k w ω).1.1) (all B bound)
  rw [show feed (D.publicInputs ω.1) k (none,∅) rs =
      Live.project (G.finalState B k w ω).1 from input]
  exact good

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
