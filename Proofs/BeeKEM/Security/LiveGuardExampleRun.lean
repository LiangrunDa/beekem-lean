module

public import Proofs.BeeKEM.Security.LiveGuardExample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Rollover

open IdealSecret

variable {P : Suite} {n : Nat} (I : Public.Inputs Bool P) (k : Nat) (u : Bool)

def replies (g : Public.Group Bool P) : Nat → Fork.History P n → Fork.History P n
  | 0, h => h
  | m + 1, h => replies (turn I u g) m (h ++ [.inl (g.issue u (message I u g)).reply])

variable {I} {leaf : Bool → Nat → P.PK} {g : Public.Group Bool P}

theorem process (h : Series.Ready I.initial leaf g) :
    I.process k (some g) (.update u) = g.issue u (message I u g) := by
  rw [Public.Inputs.process,
    ite_eq_left (Option.isSome_iff_exists.mpr ((h.local_view u).shape.member u))]
  rfl

theorem chain_script {T : Type} (gen : Series.Generated I leaf)
    (h : Series.Ready I.initial leaf g) (go : Fork.Tail P n) (m : Nat) (hist : Fork.History P n)
    (used : Finset (Bool × Nat)) (j : Nat) (save : Transcript Bool → T) :
    I.script k (some g, used) j save (chain u go m hist) =
      I.script k (some (rounds I u g m), used) j
        (fun tr ↦ save {tr with log := turns u g.rank m ++ tr.log})
        (go (replies I u g m hist)) := by
  induction m generalizing g hist save with
  | zero => rfl
  | succ m ih =>
    rw [chain, Public.Inputs.script]
    simp only [Public.Inputs.plain, process k u h, Public.reading, Public.Group.issue,
      Request.cost, Nat.add_zero]
    rw [← show turn I u g = g.publish u (message I u g) from rfl,
      ih (show Series.Ready I.initial leaf (turn I u g) from h.publish u _ _ (gen u _ _)),
      rounds_cons, turn_rank]
    rfl

variable (I) (guess : Fork.Judge P n)

def history (a b : Bits n) : Fork.History P n :=
  let start := Fork.history I ++ [.inr (some a), .inr (some b)]
  let left := replies I false (Fork.merged I) k start
  let right := replies I true (middle I k) k left
  right ++ [.inl (.snapshot (I.snapshot (some (finish I k)) k false)),
    .inl (.snapshot (I.snapshot (some (finish I k)) k true))]

def result (a b : Bits n) : Transcript Bool :=
  ⟨(finish I k).net.dag, log I k, guess (history I k a b), false⟩

theorem program (gen : Series.Generated I leaf) :
    I.tree (player k guess) k =
      .ask (Fork.rootA I) 0 fun a ↦ .ask (Fork.rootB I) 1 fun b ↦
        .stop (result I k guess a b) := by
  simp only [Public.Inputs.tree, player, Series.player, tail, Public.Inputs.script, Pair.create_step,
    Pair.add_step, Pair.deliver_step, Pair.update_step, Fork.publish_step, Fork.receiveB_step,
    Fork.receiveA_step, Fork.challengeA, Fork.challengeB, Public.reading]
  simp only [chain_script k false gen (merged_ready gen),
    chain_script k true gen (ready false gen (merged_ready gen) k)]
  rfl

theorem accept (pos : 0 < k) (a b : Bits n) :
    Game.Accept k true (result I k guess a b) ↔ guess (history I k a b) = true :=
  and_iff_right (safe I pos)

variable {Ω : Type} (D : Data Bool Ω P n) (ω : Ω) (t : Nat → Bits n) (w : Nat → Bool)

theorem run :
    Public.visible (D.controller.source.game.run (player k guess) k w (ω, t)) =
      result (D.publicInputs ω) k guess
        (if w 0 then Fork.secretA D ω else t 0) (if w 1 then Fork.secretB D ω else t 1) := by
  rw [← D.controller.tree_eval k ω (player k guess) t w,
    ← Public.mapResult_eval Public.visible, ← D.tree_project, program _ _ _ (Series.generated D ω)]
  rfl

theorem run_safe (pos : 0 < k) :
    let tr := D.controller.source.game.run (player k guess) k w (ω, t)
    BeePred tr.dag k tr.log ∧ tr.log = log (D.publicInputs ω) k ∧
      Concurrent tr.dag 2 3 ∧ challengeCount tr.log = 2 ∧
      ∀ u, ∃ s, Query.compromise u s ∈ tr.log ∧
        ∃! o, o ∈ ctou tr.dag tr.log s := by
  have visible (J : Public.Inputs Bool P) (tr : Transcript Bool) (a b : Bits n)
      (eq : Public.visible tr = result J k guess a b) :
      BeePred tr.dag k tr.log ∧ tr.log = log J k ∧ Concurrent tr.dag 2 3 ∧
        challengeCount tr.log = 2 ∧
        ∀ u, ∃ s, Query.compromise u s ∈ tr.log ∧ ∃! o, o ∈ ctou tr.dag tr.log s := by
    have dag : tr.dag = (finish J k).net.dag := congrArg Transcript.dag eq
    have calls : tr.log = log J k := congrArg Transcript.log eq
    rw [dag, calls]
    exact ⟨safe J pos, rfl, concurrent J k, two J k, fun u ↦
      ⟨_, (compromises J k u _).mpr rfl, _, (latest J pos u _).mpr rfl,
        fun o ho ↦ (latest J pos u o).mp ho⟩⟩
  exact visible _ _ _ _ (run k guess D ω t w)

theorem targetA : D.targetRoot ω k (player k guess) 1 t = some (Fork.rootA (D.publicInputs ω)) := by
  rw [Data.targetRoot, program _ _ _ (Series.generated D ω)]
  rfl

theorem targetB : D.targetRoot ω k (player k guess) 2 t = some (Fork.rootB (D.publicInputs ω)) := by
  rw [Data.targetRoot, program _ _ _ (Series.generated D ω)]
  rfl

variable {q : Nat} (x : Position.Input Ω (Bits n) q) (pad : Bits n)

theorem select :
    Position.select (D.controller.tree (player k guess) k) Public.visible pad x =
      if x.1 < q then
        (((D.publicInputs x.2.1).tree (player k guess) k).fill
          (D.rootOutput x.2.1)).probe x.1 (Position.extend x.2.2 pad)
      else none := by
  rw [Position.select, D.tree_project, Public.mapResult_probe]
  rfl

theorem selectA (lt : 1 < q) (chosen : x.1 = 1) :
    Position.select (D.controller.tree (player k guess) k) Public.visible pad x =
      some (Fork.secretA D x.2.1, fun z ↦ result (D.publicInputs x.2.1) k guess z
        (Fork.secretB D x.2.1)) := by
  rw [select, program _ _ _ (Series.generated D x.2.1), chosen, ite_eq_left lt]
  rfl

theorem selectB (lt : 2 < q) (chosen : x.1 = 2) :
    Position.select (D.controller.tree (player k guess) k) Public.visible pad x =
      some (Fork.secretB D x.2.1, fun z ↦ result (D.publicInputs x.2.1) k guess
        (Position.extend x.2.2 pad 1) z) := by
  rw [select, program _ _ _ (Series.generated D x.2.1), chosen, ite_eq_left lt]
  rfl

theorem selected (pos : 0 < k) (lt : 2 < q) (chosen : x.1 = 1 ∨ x.1 = 2) :
    ∃ key next, Position.select (D.controller.tree (player k (fun _ ↦ true)) k)
        Public.visible pad x = some (key, next) ∧ ∀ z, Game.Accept k true (next z) := by
  rcases chosen with a | b
  · rw [selectA _ _ _ _ _ (by omega) a]
    exact ⟨_, _, rfl, fun z ↦ ⟨safe _ pos, rfl⟩⟩
  · rw [selectB _ _ _ _ _ lt b]
    exact ⟨_, _, rfl, fun z ↦ ⟨safe _ pos, rfl⟩⟩

end Proofs.BeeKEM.Security.Live.Rollover
