module

public import Proofs.BeeKEM.Security.LiveWaveRound
public import Proofs.BeeKEM.Security.LiveWavePrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave.Round

open IdealSecret

variable {U T : Type} {P : Suite} {n : Nat} [DecidableEq U]
  (I : Public.Inputs U P) (k : Nat) (g : Public.Group U P) (u : U)

def entry := (post I g u).entry g.rank

variable {g u} {us : List U} {used : Finset (U × Nat)} {v : View} {t : Tree U P}

theorem Waiting.publish (h : Waiting v t g used (u :: us)) :
    I.plain k (some g, used) (.update u) =
      ⟨(some (post I g u), used), .inl (.published (g.count u + 1) (entry I g u)),
        g.rank, (post I g u).seen, false⟩ := by
  have member : (g.tree u).Member u := by
    rw [h.prior u List.mem_cons_self]
    exact h.member u List.mem_cons_self
  simp only [Public.Inputs.plain, Public.Inputs.process, Option.isSome_iff_exists.mpr member,
    ↓reduceIte]
  rfl

theorem Waiting.challenge (h : Waiting v t g used (u :: us)) :
    I.plain k (some (post I g u), used) (.challenge u (g.count u + 1)) =
      ⟨(some (post I g u), insert (u, g.count u + 1) used), .inr (some (address g u)),
        g.rank, (post I g u).seen, false⟩ := by
  have idx : (post I g u).index u (g.count u + 1) = some g.rank := g.index_new u _
  simp only [Public.Inputs.plain, Public.fetch, Public.read, h.free u List.mem_cons_self,
    ↓reduceIte, Option.bind_some, lookup, idx]
  rfl

variable (out : Public.Root U P → Bits n) (policy : ReadTree.Policy (Bits n))

def history (g : Public.Group U P) (j : Nat) : List U → List (Response U P n) →
    List (Response U P n)
  | [], h => h
  | a :: xs, h =>
    history (post I g a) (j+1) xs (h ++ [.inl (.published (g.count a + 1) (entry I g a)),
      .inr (some (policy (g.rank-1) j (out (address g a))))])

theorem Waiting.eval (h : Waiting v t g used us) (guess : Judge U P n)
    (hist : List (Response U P n)) (j : Nat) (save : Transcript U → T) :
    ((I.script k (some g, used) j save (requests guess us hist)).fill out).eval policy =
      save ⟨(finalGroup I g us).net.dag, log I g us,
        guess (history I out policy g j us hist), false⟩ := by
  induction us generalizing g used j save hist with
  | nil => rfl
  | cons a xs ih =>
    simp only [requests, Public.Inputs.script, h.publish I k, h.challenge I k, Public.reading,
      Public.Program.fill, ReadTree.eval, Request.cost, Nat.add_zero]
    rw [ih (h.next I)]
    rfl

section All

variable {m : Nat} (J : Public.Inputs (Fin (m+1)) P)
    (b : Public.Group (Fin (m+1)) P) (guess : Judge (Fin (m+1)) P n)

theorem waiting (joined : Joined 0 (guests m) b) :
    Waiting b.seen (b.net.materialize b.seen) b ∅ (List.finRange (m+1)) := by
  refine ⟨List.nodup_finRange _, fun u _ ↦ joined.sync u (everyone u), ?_,
    fun u _ ↦ (joined.members u).mpr (everyone u), fun _ _ _ ↦ Finset.notMem_empty _⟩
  intro u _
  rw [Public.Group.tree, joined.sync u (everyone u)]

def allLog :=
  record J k (none, ∅) (setup 0 (guests m)) ++ log J b (List.finRange (m+1))

def allHistory (read : Public.Root (Fin (m+1)) P → Bits n) (select : ReadTree.Policy (Bits n)) :=
  history J read select b 0 (List.finRange (m+1))
    (answers J k (none, ∅) (setup 0 (guests m)) [.inl (.ready J.initial)])

def result (read : Public.Root (Fin (m+1)) P → Bits n) (select : ReadTree.Policy (Bits n)) :
    Transcript (Fin (m+1)) :=
  ⟨(finalGroup J b (List.finRange (m+1))).net.dag, allLog k J b,
    guess (allHistory k J b read select), false⟩

theorem execute (read : Public.Root (Fin (m+1)) P → Bits n) (select : ReadTree.Policy (Bits n))
    (eq : feed J k (none, ∅) (setup 0 (guests m)) = (some b, ∅))
    (joined : Joined 0 (guests m) b) :
    ((J.tree (player guess) k).fill read).eval select = result k J b guess read select := by
  rw [Public.Inputs.tree, player, Wave.player, play, perform_script J k _ _ (initial_setup _ _), eq,
      (waiting b joined).eval J k read select]
  rfl

variable {Ω : Type} (D : Data (Fin (m+1)) Ω P n) (ω : Ω) (tape : Nat → Bits n)
    (w : Nat → Bool)

theorem run :
    let H := D.publicInputs ω
    ∃ g, Joined 0 (guests m) g ∧
      Public.visible (D.controller.source.game.run (player guess) k w (ω, tape)) =
        result k H g guess (D.rootOutput ω) (Controller.schedule w tape) := by
  obtain ⟨g, state, joined, _⟩ := start (D.publicInputs ω) k
  refine ⟨g, joined, ?_⟩
  rw [← D.controller.tree_eval k ω (player guess) tape w,
    ← Public.mapResult_eval Public.visible, ← D.tree_project]
  exact execute k _ g guess _ _ state joined

end All
end Proofs.BeeKEM.Security.Live.Wave.Round
