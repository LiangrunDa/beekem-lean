module

public import Proofs.BeeKEM.PPT.Frontier.PivotTraceBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open MeasureTheory IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select Levels
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Agreement

section Prefix

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (w : Nat → Bool)
    {x y : Coins Ω (Bits n)}

private theorem frames_prefix (j : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    {l : Nat} (pre : Before l x y)
    (enough : st.2 + challengeCount ((D.derived f).game.execute k x w j st a).log ≤ l) :
    frames (D.derived f).game k x w j st a = frames (D.derived f).game k y w j st a := by
  induction a generalizing j st with
  | stop => rfl
  | ask r next ih =>
    rw [Game.execute] at enough
    dsimp only at enough
    rw [Transcript.count] at enough
    let ans := (D.derived f).game.call k x st r (resulting r (w j))
    have first := call_before (D.derived f) k st r (resulting r (w j)) pre (by omega)
    have rest : ans.state.2 +
        challengeCount ((D.derived f).game.execute k x w (j + r.cost) ans.state
          (next ans.reply)).log ≤ l := by
      rw [show ans.state.2 = st.2 + r.cost from (D.derived f).advance k x st r _, Nat.add_assoc]
      exact enough
    dsimp only [frames]
    rw [← first, ih ans.reply (j+r.cost) ans.state rest]

private theorem journal_prefix (A : Ω → Veil.Player U P n)
    (pre : Before (challengeCount ((D.derived f).game.run (A x.1) k w x).log) x y) :
    journal (D.derived f).game k x w (A x.1) = journal (D.derived f).game k y w (A y.1) := by
  have init : (D.derived f).game.init k x = (D.derived f).game.init k y := by
    simp only [Source.game, pre.1]
  dsimp only [journal]
  rw [← init, ← pre.1]
  exact frames_prefix D f k w _ _ _ pre (Nat.zero_add _).le

end Prefix

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z))
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem pivotJournal_measurable (b : Bool)
    (p : List (Frame (User (m z)) (Draw (P z) (m z) (q z) (h z)) (P z) (bits z)) → Prop) :
    MeasurableSet {ω | p (pivotJournal hh S z k f A b ω)} := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let D := Phase.Private.protocol S hh m q z
  let B := fun x ↦ A (Derived.tags (m := m z) (h := h z) x)
  apply measurableSet_of_prefix
  intro x hx
  refine ⟨challengeCount ((D.derived f).game.run (B x.1) k (fun _ ↦ b) x).log, ?_⟩
  intro y pre
  exact (congrArg p (journal_prefix D f k (fun _ ↦ b) B pre)).mp hx

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces
