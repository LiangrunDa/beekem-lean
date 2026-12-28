module

public import Proofs.BeeKEM.Security.GeneralGateLayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Gate

open Public

variable {U T : Type} [DecidableEq U] {P : Suite} {n k : Nat}
  {I J : Inputs U P} {roots : Root U P → Prop} {give : U → P.PK → Prop}
  {s : Public.State U P} {a : Strategy U (Archive.Response U P n)}
  {A : Game.Player U (Archive.Response U P n)}
  (check : Nat → P.PK → Bool) (known : P.PK → Bool)

theorem screen_follows (many : I.FollowsOpen k roots give s a) :
    I.FollowsOpen k roots give s (Screen.guard known a) := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    rw [Screen.guard]
    refine ⟨many.1, ?_⟩
    intro y
    dsimp only
    split
    · exact ih y (many.2 y)
    · trivial

theorem replace_compromise (J : Inputs U P) (many : I.FollowsOpen k roots give s a) :
    ({I with compromise := J.compromise} : Inputs U P).FollowsOpen k roots give s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    let M := {I with compromise := J.compromise}
    have same : (M.plain k s r).state = (I.plain k s r).state := by
      cases r with
      | create u xs => cases xs <;> cases state : s.1 <;> simp only [Inputs.plain, M, state] <;> rfl
      | _ => cases state : s.1 <;> simp only [Inputs.plain, M, state] <;> rfl
    refine ⟨?_, ?_⟩
    · cases r <;> exact many.1
    · intro y
      rw [same]
      exact ih y (many.2 y)

theorem guard_both_script (many : I.FollowsOpen k roots (fun _ _ ↦ True) s a)
    (initial : I.initial = J.initial)
    (compare : ∀ p, roots p →
      (Pass check p.op (I.patch p.author p.op p.tree) →
        I.patch p.author p.op p.tree = J.patch p.author p.op p.tree) ∧
      (¬ Pass check p.op (I.patch p.author p.op p.tree) →
        ¬ Pass check p.op (J.patch p.author p.op p.tree)))
    (left : Screen.Lists I) (right : Screen.Lists J)
    (held : I.Agrees J (fun _ p ↦ known p = true))
    (j : Nat) (save : Transcript U → T) :
    I.script k s j save (guard check (Screen.guard known a)) =
      J.script k s j save (guard check (Screen.guard known a)) := by
  let M := {I with compromise := J.compromise}
  trans M.script k s j save (guard check (Screen.guard known a))
  · rw [guard_commute]
    exact Screen.guard_script (J := M) known (follows check many) rfl (fun _ _ ↦ rfl)
      left right held j save
  · exact guard_script check (screen_follows known (replace_compromise J many))
      initial compare (fun _ _ _ ↦ rfl) j save

theorem player_both_tree (many : I.OpenMulti k A roots (fun _ _ ↦ True))
    (initial : I.initial = J.initial)
    (compare : ∀ p, roots p →
      (Pass check p.op (I.patch p.author p.op p.tree) →
        I.patch p.author p.op p.tree = J.patch p.author p.op p.tree) ∧
      (¬ Pass check p.op (I.patch p.author p.op p.tree) →
        ¬ Pass check p.op (J.patch p.author p.op p.tree)))
    (left : Screen.Lists I) (right : Screen.Lists J)
    (held : I.Agrees J (fun _ p ↦ known p = true)) :
    I.tree (player check (Screen.player known A)) k =
      J.tree (player check (Screen.player known A)) k := by
  rw [Inputs.tree, Inputs.tree, ← initial]
  exact guard_both_script check known many initial compare left right held 0 id

omit [DecidableEq U] in
theorem queries_both {q : Nat} (limit : Game.QueryBound A q) :
    Game.QueryBound (player check (Screen.player known A)) q :=
  queries check (Screen.queries known limit)

end Proofs.BeeKEM.Security.Live.Gate
