module

public import Proofs.BeeKEM.Security.SelectLevelsGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Gate

open Public

variable {U T : Type} [DecidableEq U] {P : Suite} {n k : Nat}
  {I J : Inputs U P} {roots : Root U P → Prop} {give : U → P.PK → Prop}
  (check : Nat → Nat → P.PK → Bool)

theorem pass_issue (g : Public.Group U P) (u : U) (m : Patch P) (ds : List P.PK) :
    pass (n := n) check (.update u) (.inl (g.issue u (.update u m ds)).reply) = true ↔
      Pass check g.rank m := by
  have msg : (g.network u (.update u m ds)).msg g.rank = .update u m ds := ite_eq_left rfl
  change (match (g.network u (.update u m ds)).msg g.rank with
    | .update _ path _ => inspect check g.rank path
    | _ => true) = true ↔ _
  rw [msg]
  exact inspect_iff check _ _

theorem missing (I : Inputs U P) (k : Nat) {s : Public.State U P} {g : Public.Group U P} {u : U}
    (state : s.1 = some g) (legal : ((g.tree u).key u).isSome = true)
    (bad : ¬ Pass check g.rank (I.patch u g.rank (g.tree u)))
    (j : Nat) (save : Transcript U → T)
    (next : Archive.Response U P n → Strategy U (Archive.Response U P n)) :
    I.script k s j save (guard check (.ask (.update u) next)) =
      .stop (save ⟨(g.network u (.update u (I.patch u g.rank (g.tree u))
        ((g.tree u).direct u))).dag, [.update u g.rank], false, false⟩) := by
  have fail := mt (pass_issue (n := n) check g u (I.patch u g.rank (g.tree u))
    ((g.tree u).direct u)).mp bad
  simp only [guard, Inputs.script, Inputs.plain, state, Inputs.process, legal, ↓reduceIte,
    Public.reading, fail]
  rfl

theorem guard_script {s : Public.State U P} {a : Strategy U (Archive.Response U P n)}
    (many : I.FollowsOpen k roots give s a)
    (initial : I.initial = J.initial)
    (compare : ∀ p, roots p →
      (Pass check p.op (I.patch p.author p.op p.tree) →
        I.patch p.author p.op p.tree = J.patch p.author p.op p.tree) ∧
      (¬ Pass check p.op (I.patch p.author p.op p.tree) →
        ¬ Pass check p.op (J.patch p.author p.op p.tree)))
    (held : I.Agrees J give) (j : Nat) (save : Transcript U → T) :
    I.script k s j save (guard check a) = J.script k s j save (guard check a) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    by_cases ok : I.OpenAt k (fun p ↦ roots p ∧ Pass check p.op (I.patch p.author p.op p.tree))
        give s.1 r
    · have step := I.plain_eq J (s := s) (k := k)
        (ok.needs initial (fun p h ↦ (compare _ h.1).1 h.2) held)
      rw [guard, Inputs.script, Inputs.script]
      dsimp only
      rw [← step]
      apply congrArg _
      funext y
      split
      · exact ih y (many.2 y) _ _
      · rfl
    · cases r with
      | update u =>
        have orig := many.1
        cases state : s.1 with
        | none =>
          rw [state] at ok
          exact (ok trivial).elim
        | some g =>
          rw [state] at orig ok
          have legal : ((g.tree u).key u).isSome = true :=
            by_contra fun h ↦ ok fun yes ↦ (h yes).elim
          have allowed := orig legal
          have bad : ¬ Pass check g.rank (I.patch u g.rank (g.tree u)) :=
            fun yes ↦ ok fun _ ↦ ⟨allowed, yes⟩
          rw [missing check I k state legal bad, missing check J k state legal
            ((compare _ allowed).2 bad)]
          rfl
      | compromise => exact (ok many.1).elim
      | _ =>
        have orig := many.1
        cases state : s.1 <;> rw [state] at orig ok <;> exact (ok orig).elim

theorem player_tree {A : Game.Player U (Archive.Response U P n)}
    (many : I.OpenMulti k A roots give) (initial : I.initial = J.initial)
    (compare : ∀ p, roots p →
      (Pass check p.op (I.patch p.author p.op p.tree) →
        I.patch p.author p.op p.tree = J.patch p.author p.op p.tree) ∧
      (¬ Pass check p.op (I.patch p.author p.op p.tree) →
        ¬ Pass check p.op (J.patch p.author p.op p.tree)))
    (held : I.Agrees J give) : I.tree (player check A) k = J.tree (player check A) k := by
  rw [Inputs.tree, Inputs.tree, ← initial]
  exact guard_script check many initial compare held 0 id

variable {s : Public.State U P} {a : Strategy U (Archive.Response U P n)}
  {A : Game.Player U (Archive.Response U P n)} (known : P.PK → Bool)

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
  · exact guard_script check (Live.Gate.screen_follows known (Live.Gate.replace_compromise J many))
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

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Gate
