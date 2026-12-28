module

public import Proofs.BeeKEM.Security.GeneralAncestorIsolation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  {x u a : U} {c ctr : Nat} {p : P.PK} {τ : Tape P} {z : Snapshot U P}

def AncestorEntry (y : Sample U P) (c : Nat) (x : U) (address : Option Nat) : Prop :=
  ∃ idx, entry y.net idx = address ∧
    Ancestor y.net y.ops y.seen (.person x idx) (.layer c 0)

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n))

theorem held_off_ancestors
    (safe : let t := D.controller.source.game.run A k w ω
      BeePred t.dag k t.log)
    (hi : c ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops c = .update u τ)
    (challenge : Query.challenge a ctr c ∈ (D.controller.source.game.run A k w ω).log)
    (ready : PathReady (D.controller.final A k w ω).net
      (D.controller.source.game.run A k w ω).log k c u)
    (answer : (x, z) ∈ snapshots D k ω w A)
    (enrolled : let y := D.controller.final A k w ω
      EnrolledFirst y.net y.seen x)
    (current : let y := D.controller.final A k w ω
      Ancestor.Current y.net y.ops y.seen c x)
    (distinct : let y := D.controller.final A k w ω
      UniqueEntry y.net (y.net.dag.atEvent c) x)
    (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    ∃ address, Used y x address ∧ p = value D ω.1 x address ∧ ¬ AncestorEntry y c x address := by
  let y := D.controller.final A k w ω
  have safe' : BeePred y.net.dag k (D.controller.source.game.run A k w ω).log := by
    rw [D.controller.final_graph]
    exact safe
  obtain ⟨address, used, key, kept⟩ := held_source D k ω w A answer hp
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  have hist := record D k ω w A logged enrolled
  refine ⟨address, used, key, ?_⟩
  rintro ⟨i, rfl, src⟩
  exact kept.off_ancestor (safe'.operations y.closed) hist (ready.operations y.seen)
    y.closed y.honest hi up (operationLog.challenge.mpr ⟨challenge, hi⟩) current distinct src

theorem held_selection
    (safe : let t := D.controller.source.game.run A k w ω
      BeePred t.dag k t.log)
    (hi : c ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops c = .update u τ)
    (challenge : Query.challenge a ctr c ∈ (D.controller.source.game.run A k w ω).log)
    (ready : PathReady (D.controller.final A k w ω).net
      (D.controller.source.game.run A k w ω).log k c u)
    (answer : (x, z) ∈ snapshots D k ω w A)
    (enrolled : let y := D.controller.final A k w ω
      EnrolledFirst y.net y.seen x)
    (current : let y := D.controller.final A k w ω
      Ancestor.Current y.net y.ops y.seen c x)
    (selected : Option Nat → Prop)
    (roots : ∀ r, selected r → AncestorEntry (D.controller.final A k w ω) c x r)
    (one : ∀ r s, selected r → selected s → value D ω.1 x r = value D ω.1 x s → r = s)
    (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    ∃ address, Used y x address ∧ p = value D ω.1 x address ∧ ¬ selected address := by
  let y := D.controller.final A k w ω
  have safe' : BeePred y.net.dag k (D.controller.source.game.run A k w ω).log := by
    rw [D.controller.final_graph]
    exact safe
  obtain ⟨address, used, key, kept⟩ := held_source D k ω w A answer hp
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  have hist := record D k ω w A logged enrolled
  by_cases hit : selected address
  · obtain ⟨idx, rfl, path⟩ := roots address hit
    obtain ⟨r, ⟨mem, pk⟩, _⟩ := path.to_root y.closed y.honest hi up
    obtain ⟨j, alt, absent⟩ := alternative (safe'.operations y.closed) hist
      (ready.operations y.seen) y.closed y.honest hi up
      (operationLog.challenge.mpr ⟨challenge, hi⟩) current path pk
    have sub := y.net.dag.event_subset y.closed hi
    have same := (issued_value D k ω w A mem pk).2
    obtain ⟨used', key'⟩ := issued_value D k ω w A (issued_subset _ _ sub alt.issued) alt.key
    have eq := same.symm.trans key'
    exact ⟨_, used', key.trans eq, fun second ↦ absent (one _ _ hit second eq ▸ kept)⟩
  · exact ⟨address, used, key, hit⟩

end Proofs.BeeKEM.Security.Live.Archive
