module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyWalk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open IdealSecret Wide Wide.Select.Common.Pack

variable {m q : Nat} {P : Suite} {Ω : Type} {n : Nat}

namespace Journal

theorem finish_graph (I : Public.Inputs (User m) P) (k : Nat)
    (out : Public.Root (User m) P → Bits n) (w : Nat → Bool) (y : Nat → Bits n)
    (i : Wide.Slot q) (j : Nat) (pos : 0 < j) (hi : j ≤ i.val+1)
    (st : Public.State (User m) P) (p : Play (User m) P n) (count : Nat) (ok : Ready st) :
    let t := Journey.finish I k out w y st count p
    t.dag.past j =
      (Syntax.dag ((key (throughRow i t.log)).foldl read (trim (Syntax.state st)))).past j := by
  induction p generalizing st count with
  | stop =>
    change (Public.graph st).past j = (Syntax.dag (trim (Syntax.state st))).past j
    rw [trim_dag ok.canonical,Syntax.dag_project]
  | ask r next ih =>
    rw [Journey.finish]
    dsimp only [Transcript.record]
    rw [throughRow,fold_step I k ok r]
    have ready := (forward I k ok r).1
    split
    · rename_i stop
      have eq := (endsAt_iff i _).mp stop
      have now : j < Public.boundary (I.plain k st r).state.1 := by
        rcases issued_plain I k st r with ⟨_,same⟩ | ⟨_,more⟩ <;> omega
      have seen := ready.all j pos now
      rw [Journey.retained I k out w y _ _ _ j seen]
      change _ = (Syntax.dag (trim (Syntax.state (I.plain k st r).state))).past j
      rw [trim_dag ready.canonical,Syntax.dag_project]
    exact ih _ _ _ ready

end Journal

structure Replayed (t : Transcript (User m)) : Prop extends Ground t where
  decoded : ∀ {d : Nat} (i : Wide.Slot d) j, 0 < j → j ≤ i.val+1 →
    t.dag.past j = (Journal.decode (Journal.key (throughRow i t.log))).past j

theorem Replayed.derived (D : Data (User m) Ω P n) (f : Transform Ω n)
    (A : Phase.Player (User m) P n) (k : Nat) (w : Nat → Bool)
    (x : Ω) (y : Nat → Bits n) :
    Replayed (Public.visible ((D.derived f).game.run A k w (x,y))) := by
  refine ⟨Ground.derived D f A k w (x,y),?_⟩
  intro d i j pos hi
  rw [Journey.derived]
  exact Journal.finish_graph _ _ _ _ _ i j pos hi _ _ _ Journal.begin_state

theorem Replayed.equal_at {t v : Transcript (User m)} {s : Wide.Slot q}
    (l : Replayed t) (r : Replayed v) (same : throughRow s t.log = throughRow s v.log) :
    EqualAt t v s :=
  ⟨same,fun j pos hi ↦ by rw [l.decoded s j pos hi,r.decoded s j pos hi,same]⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning
