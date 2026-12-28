module

public import Proofs.BeeKEM.Security.GeneralAfterCut

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} [DecidableEq U] {n : Nat}
  {x a : U} {r c ctr : Nat} {p : P.PK} {z : Snapshot U P}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n))

theorem held_after_cut_local (answer : (x, z) ∈ snapshots D k ω w A)
    (early : EarlierAdds (D.controller.final A k w ω).net z.seen x r)
    (after : AfterCut (D.controller.final A k w ω).net z.seen x k r)
    (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    ∃ i ∈ y.seen, r < i ∧ (y.net.msg i).Rotates x ∧ p = (D.tape ω.1 x i).key 0 := by
  obtain ⟨address, _, key, kept⟩ := held_source D k ω w A answer hp
  obtain ⟨i, hi, late, rot, rfl⟩ := after.retained early kept
  exact ⟨i, ((recorded D k ω w A).capture x z answer).subset hi, late, rot, key⟩

theorem held_after_cut (answer : (x, z) ∈ snapshots D k ω w A)
    (enrolled : let y := D.controller.final A k w ω
      EnrolledFirst y.net y.seen x)
    (after : AfterCut (D.controller.final A k w ω).net z.seen x k r)
    (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    ∃ i ∈ y.seen, r < i ∧ (y.net.msg i).Rotates x ∧ p = (D.tape ω.1 x i).key 0 :=
  held_after_cut_local D k ω w A answer
    (.of_enrolled enrolled ((recorded D k ω w A).capture x z answer).subset) after hp

theorem cut_received
    (safe : let t := D.controller.source.game.run A k w ω
      BeePred t.dag k t.log)
    (challenge : Query.challenge a ctr c ∈ (D.controller.source.game.run A k w ω).log)
    (up : IsUpdate (D.controller.source.game.run A k w ω).log c)
    (answer : (x, z) ∈ snapshots D k ω w A)
    (seen : c ∈ z.seen) (le : r ≤ c) :
    AfterCut (D.controller.final A k w ω).net z.seen x k r := by
  let y := D.controller.final A k w ω
  have safe' : BeePred y.net.dag k (D.controller.source.game.run A k w ω).log := by
    rw [D.controller.final_graph]
    exact safe
  have data := (recorded D k ω w A).capture x z answer
  have hi := data.subset seen
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  exact AfterCut.received (safe'.operations y.closed)
    (operationLog.challenge.mpr ⟨challenge, hi⟩)
    (operationLog.compromise.mpr ⟨logged, data.subset⟩) data.closed
    (fun j hj ↦ rotations D k ω w A j (data.subset hj)) seen
    ((operationLog.isUpdate hi).mpr up) le

theorem cut_advanced
    (safe : let t := D.controller.source.game.run A k w ω
      BeePred t.dag k t.log)
    (challenge : Query.challenge a ctr c ∈ (D.controller.source.game.run A k w ω).log)
    (hi : c ∈ (D.controller.final A k w ω).seen)
    (answer : (x, z) ∈ snapshots D k ω w A)
    (seen : let t := D.controller.source.game.run A k w ω
      Advanced t.dag t.log k c z.seen)
    (early : let y := D.controller.final A k w ω
      ∀ i ∈ z.seen, i ≤ r → (y.net.msg i).Rotates x → i ∈ y.net.dag.atEvent c) :
    AfterCut (D.controller.final A k w ω).net z.seen x k r := by
  let y := D.controller.final A k w ω
  have safe' : BeePred y.net.dag k (D.controller.source.game.run A k w ω).log := by
    rw [D.controller.final_graph]
    exact safe
  have data := (recorded D k ω w A).capture x z answer
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  have advanced : Advanced y.net.dag (processed D k ω w A) k c z.seen := by
    rw [D.controller.final_graph]
    intro pos
    obtain ⟨i, mem, up, no⟩ := seen pos
    exact ⟨i, mem, (operationLog.isUpdate (data.subset mem)).mpr up, no⟩
  exact AfterCut.advanced (safe'.operations y.closed)
    (operationLog.challenge.mpr ⟨challenge, hi⟩)
    (operationLog.compromise.mpr ⟨logged, data.subset⟩) data.closed
    (fun j hj ↦ rotations D k ω w A j (data.subset hj)) advanced early

end Proofs.BeeKEM.Security.Live.Archive
