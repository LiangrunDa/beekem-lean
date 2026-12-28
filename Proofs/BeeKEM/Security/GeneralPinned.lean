module

public import Proofs.BeeKEM.Security.LiveGuardApproval

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

variable {U T : Type} {P : Suite} {n i k : Nat}

def Pinned (p q : Root U P) : Prop := q.op = p.op → q = p

variable [DecidableEq U] {roots : Root U P → Prop} {give : U → P.PK → Prop}
  {p : Root U P} {r : Request U} {g : Group U P} {u : U} {s : State U P}

theorem Group.pin (g : Group U P) (u : U) (m : Message U P) :
    Covered (some (g.publish u m)) (Pinned ⟨u, g.rank, g.tree u⟩) := by
  apply Covered.of_some
  intro j _ _ eq
  change j = g.rank at eq
  subst j
  exact g.rootAt_new u m

theorem Group.pinned_at (g : Group U P) (i : Nat) :
    Covered (some g) (Pinned (g.rootAt i)) := by
  apply Covered.of_some
  intro j _ _ eq
  exact congrArg g.rootAt eq

theorem Covered.before {b : Option (Group U P)} (ge : boundary b ≤ i) :
    Covered b (fun q ↦ q.op < i) := by
  intro g eq j hj _
  subst b
  exact (lt_nextId hj).trans_le ge

namespace Inputs

variable {I : Inputs U P} {a : Strategy U (Controller.Reply n (Reply U P))}
  {next : Controller.Reply n (Reply U P) → Strategy U (Controller.Reply n (Reply U P))}

theorem update_pinned (I : Inputs U P) (k : Nat)
    (state : s.1 = some g) (legal : ((g.tree u).key u).isSome = true) :
    Covered (I.plain k s (.update u)).state.1 (Pinned ⟨u, g.rank, g.tree u⟩) ∧
      boundary (I.plain k s (.update u)).state.1 = g.rank + 1 := by
  simp only [plain, state, process, legal, ↓reduceIte]
  exact ⟨g.pin u _, g.issue_rank u _⟩

theorem read_pinned (I : Inputs U P) (k : Nat)
    (hit : (I.plain k s r).reply = .inr (some p)) :
    Covered s.1 (Pinned p) ∧ p.op < boundary s.1 := by
  refine ⟨?_, I.read_covered k (Covered.before le_rfl) hit⟩
  cases state : s.1 with
  | none => exact covered_none _
  | some b =>
    have all : Covered s.1 (fun q ↦ q = b.rootAt q.op) := by
      rw [state]
      exact Covered.of_some fun _ _ _ ↦ rfl
    have eq : p = b.rootAt p.op := I.read_covered k all hit
    rw [eq]
    exact b.pinned_at _

theorem OpenAt.later {b : Option (Group U P)} (h : I.OpenAt k roots give b r)
    (past : i < boundary b) : I.OpenAt k (fun p ↦ roots p ∧ i < p.op) give b r := by
  cases r with
  | update u =>
    cases b with
    | none => trivial
    | some b => exact fun ok ↦ ⟨h ok, past⟩
  | compromise => exact h
  | _ => cases b <;> exact h

theorem FollowsOpen.later (many : I.FollowsOpen k roots give s a)
    (past : i < boundary s.1) :
    I.FollowsOpen k (fun p ↦ roots p ∧ i < p.op) give s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r _ ih =>
    exact ⟨many.1.later past, fun y ↦ ih y (many.2 y) (past.trans_le (I.plain_mono k s r))⟩

theorem FollowsOpen.pinned (many : I.FollowsOpen k roots give s a)
    (hist : Covered s.1 (Pinned p)) (past : p.op < boundary s.1)
    (j : Nat) (save : Transcript U → T) : (I.script k s j save a).All (Pinned p) := by
  have frozen : I.FollowsOpen k (Pinned p) give s a :=
    (many.later past).mono (fun _ h eq ↦ (h.2.ne' eq).elim) (fun _ _ h ↦ h)
  exact frozen.script_roots hist j save

theorem FollowsOpen.after_update (many : I.FollowsOpen k roots give s (.ask (.update u) next))
    (state : s.1 = some g) (legal : ((g.tree u).key u).isSome = true)
    (y : Controller.Reply n (Reply U P)) (j : Nat) (save : Transcript U → T) :
    let t := (I.plain k s (.update u)).state
    I.FollowsOpen k (fun q ↦ roots q ∧ g.rank < q.op) give t (next y) ∧
      (I.script k t j save (next y)).All (Pinned ⟨u, g.rank, g.tree u⟩) := by
  obtain ⟨hist, bound⟩ := I.update_pinned k state legal
  have past := (Nat.lt_succ_self _).trans_eq bound.symm
  exact ⟨(many.2 y).later past, (many.2 y).pinned hist past j save⟩

theorem FollowsOpen.from_read (many : I.FollowsOpen k roots give s (.ask r next))
    (hit : (I.plain k s r).reply = .inr (some p))
    (j : Nat) (save : Transcript U → T) :
    (I.script k s j save (.ask r next)).All (Pinned p) := by
  obtain ⟨hist, past⟩ := I.read_pinned k hit
  exact many.pinned hist past j save

end Inputs
end Proofs.BeeKEM.Security.Live.Public
