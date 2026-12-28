module

public import Proofs.BeeKEM.Security.GeneralAddressGone

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

namespace Archive

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n i c k idx : Nat}
  {x b : U} {y : Sample U P} {p : P.PK} {g : DAG} {qs : List (Query U)}

structure PublicLog (y : Sample U P) (g : DAG) (qs : List (Query U)) : Prop where
  graph : y.net.dag = g
  records : RecordsRotations y.net qs y.seen

theorem public_log (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (A : Game.Player U (Response U P n)) :
    let t := D.controller.source.game.run A k w ω
    PublicLog (D.controller.final A k w ω) t.dag t.log := by
  refine ⟨D.controller.final_graph A k w ω, ?_⟩
  intro j hj u
  have actual := rotations D k ω w A j hj u
  exact ⟨fun event ↦ actual.mp (operationLog.update.mpr ⟨event, hj⟩),
    fun rot ↦ (operationLog.update.mp (actual.mpr rot)).1⟩

theorem public_log_derived (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (A : Game.Player U (Response U P n)) :
    let t := (D.derived f).game.run A k w ω
    PublicLog (D.derivedFinal f A k w ω) t.dag t.log := by
  rw [Data.adapt_run, Data.adapt_final]
  exact public_log D k ω w _

theorem PublicLog.last (log : PublicLog y g qs) (hc : c ∈ y.seen)
    (cur : CurrentIndex y.net (y.net.dag.atEvent c) x p idx)
    (rot : entry y.net idx = some i)
    (published : Query.update b i ∈ qs) : LastRotation g qs c b i := by
  obtain rfl := entry_some rot
  obtain ⟨hi, add | own⟩ := issued_succ_iff.mp cur.issued
  · cases msg : y.net.msg i <;> simp [msg, Message.Adds, entry, Network.isUpdate] at add rot
  have sub := y.net.dag.event_subset y.closed hc
  have other := (log.records _ (sub hi) b).mp published
  have eq : b = x := by
    cases msg : y.net.msg i <;> simp [msg, Message.Rotates] at own other
    exact other.trans own.symm
  subst b
  rw [← log.graph]
  refine ⟨hi, ?_⟩
  intro j hj update
  exact Nat.le_of_succ_le_succ (cur.latest j hj ((log.records _ (sub hj) x).mp update))

theorem PublicLog.gone (log : PublicLog y g qs) (hc : c ∈ y.seen)
    (cur : CurrentIndex y.net (y.net.dag.atEvent c) x p idx)
    (rot : entry y.net idx = some i) : RotationGone g qs k c i :=
  RotationGone.last fun _ published ↦ log.last hc cur rot published

end Archive

namespace Wide.Origin

variable {P : Suite} {m h q k c idx : Nat} {hh : 0 < h} {g : DAG}
  {qs : List (Query (User m))} {y : BeeKEM.Sample (User m) P} {b : User m} {p : P.PK}

theorem Bounded.current (bound : Bounded q y) (log : Archive.PublicLog y g qs)
    (hc : c ∈ y.seen) (cur : CurrentIndex y.net (y.net.dag.atEvent c) b p idx)
    (init : Archive.InitialGone qs k c b ∨ Archive.Refreshed y.net (y.net.dag.atEvent c) b 0) :
    Gone g qs k c (personal q hh b (Archive.entry y.net idx)) := by
  cases eq : Archive.entry y.net idx with
  | none =>
    rcases init with initial | warm
    · exact initial
    · obtain ⟨_, _, _, _, address⟩ := warm.after cur
      rw [eq] at address
      contradiction
  | some i =>
    have hi : i ∈ y.seen := by
      have issued := cur.issued
      rw [Archive.entry_some eq] at issued
      exact y.net.dag.event_subset y.closed hc (issued_succ_iff.mp issued).1
    exact .inr (by rw [bound.number hi]; exact log.gone hc cur eq)

end Wide.Origin
end Proofs.BeeKEM.Security.Live
