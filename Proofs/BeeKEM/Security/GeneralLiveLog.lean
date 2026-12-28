module

public import Proofs.BeeKEM.Security.GeneralLiveReplies

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}

def EnrolledFirst (N : Network U P) (all : View) (x : U) : Prop :=
  ∀ i j, i ∈ all → j ∈ all → (N.msg i).Adds x → (N.msg j).Rotates x → i < j

variable {D : Data U Ω P n} {y : Sample U P} {i j : Nat} {x : U} {st : State U Ω P}

theorem author (hi : i ∈ y.seen) (rot : (y.net.msg i).Rotates x) :
    (y.ops i).author = x := by
  rw [(y.honest i hi).2] at rot
  cases eq : y.ops i <;> rw [eq] at rot
  · contradiction
  · contradiction
  · exact Eq.symm rot

theorem ordered_at (hi : i ∈ (D.sample st).seen) (hj : j ∈ (D.sample st).seen)
    (lt : i < j) (eq : ((D.sample st).ops i).author = ((D.sample st).ops j).author) :
    i ∈ (D.sample st).net.dag.past j := by
  rcases st with ⟨_, _ | g⟩
  · exact False.elim (Finset.notMem_empty _ hi)
  · exact g.ordered i hi j hj lt eq

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n)) {s : View}

abbrev processed : List (Query U) :=
  operationLog (D.controller.final A k w ω).seen (D.controller.source.game.run A k w ω).log

theorem rotations :
    let y := D.controller.final A k w ω
    RecordsRotations y.net (processed D k ω w A) y.seen := by
  intro y i hi u
  rw [processed, operationLog.update]
  refine ⟨fun hx ↦ ?_, fun rot ↦ ⟨D.publishes.rotated _ k ω w i hi u rot, hi⟩⟩
  exact ((recorded D k ω w A).updates u i hx.1 |>.resolve_left
    (D.numbered.present _ _ hi).1.ne').2

theorem ordered (u : U) :
    OrderedRotations (D.controller.final A k w ω).net.dag (processed D k ω w A) u := by
  intro i j hi hj
  have im := (operationLog.update.mp hi).2
  have jm := (operationLog.update.mp hj).2
  have logs := rotations D k ω w A
  have eq := (author im ((logs i im u).mp hi)).trans (author jm ((logs j jm u).mp hj)).symm
  rcases lt_trichotomy i j with lt | eq | gt
  · exact .inl (Finset.mem_insert_of_mem (ordered_at (D := D) im jm lt eq))
  · exact .inl (Finset.mem_insert.mpr (.inl eq))
  · exact .inr (Finset.mem_insert_of_mem (ordered_at (D := D) jm im gt eq.symm))

theorem view_of_compromise (logged : Query.compromise x s ∈
    (D.controller.source.game.run A k w ω).log) :
    let y := D.controller.final A k w ω
    s ⊆ y.seen ∧ y.net.dag.Closed s := by
  obtain ⟨z, hz, rfl⟩ := (snapshots_iff D k ω w A x s).mp logged
  have info := (recorded D k ω w A).capture x z hz
  exact ⟨info.subset, info.closed⟩

theorem record (logged : Query.compromise x s ∈ (D.controller.source.game.run A k w ω).log)
    (enrolled : let y := D.controller.final A k w ω
      EnrolledFirst y.net y.seen x) :
    let y := D.controller.final A k w ω
    ArchiveRecord y.net y.seen (processed D k ω w A) x s := by
  obtain ⟨sub, closed⟩ := view_of_compromise D k ω w A logged
  exact ⟨operationLog.compromise.mpr ⟨logged, sub⟩, sub, closed, rotations D k ω w A,
    ordered D k ω w A x, enrolled⟩

theorem archiveLog
    (enrolled : let y := D.controller.final A k w ω
      ∀ u v, Query.compromise u v ∈ (D.controller.source.game.run A k w ω).log →
        EnrolledFirst y.net y.seen u) :
    let y := D.controller.final A k w ω
    ArchiveLog y.net y.seen (processed D k ω w A) := by
  intro y u v hv
  have logged := (operationLog.compromise.mp hv).1
  exact record D k ω w A logged (enrolled u v logged)

theorem snapshots_valid
    (enrolled : let y := D.controller.final A k w ω
      ∀ u, EnrolledFirst y.net y.seen u)
    (updates : let log := (D.controller.source.game.run A k w ω).log
      ∀ u v, Query.compromise u v ∈ log → ∃ i ∈ v, IsUpdate log i) :
    let y := D.controller.final A k w ω
    Snapshots y.net (processed D k ω w A) y.seen := by
  have logs := archiveLog D k ω w A (fun u _ _ ↦ enrolled u)
  refine ⟨fun _ _ hv ↦ (logs _ _ hv).subset, fun _ _ hv ↦ (logs _ _ hv).closed,
    rotations D k ω w A, ordered D k ω w A, ?_, enrolled⟩
  intro u v hv
  obtain ⟨logged, sub⟩ := operationLog.compromise.mp hv
  obtain ⟨i, hi, up⟩ := updates u v logged
  exact ⟨i, hi, (operationLog.isUpdate (sub hi)).mpr up⟩

end Proofs.BeeKEM.Security.Live.Archive
