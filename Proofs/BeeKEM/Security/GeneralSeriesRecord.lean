module

public import Proofs.BeeKEM.Security.GeneralSeriesReplies

@[expose] public section

namespace Proofs.BeeKEM.Security

open SingleChallenge IdealSecret

variable {P : Suite} {n : Nat} {Ω : Type}

theorem Controller.Publishes.rotated {U S R : Type} [DecidableEq U]
    {D : Controller U Ω S R P n} (pub : D.Publishes) (A : Game.Player U (Controller.Reply n R))
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    let y := D.final A k w ω
    ∀ i ∈ y.seen, ∀ x, (y.net.msg i).Rotates x →
      Query.update x i ∈ (D.source.game.run A k w ω).log := by
  intro y i hi x rot
  let start := D.source.game.init k ω
  rcases pub.trace k ω w 0 start.1 (A start.2) i hi with ⟨old, _⟩ | ⟨q, mem, issued⟩
  · change i ∈ (D.sample (D.init k ω.1).1).seen at old
    simp [pub.empty] at old
  · change Published i q (y.net.msg i) at issued
    cases eq : y.net.msg i with
    | update u path ds =>
      rw [eq] at rot issued
      obtain rfl : x = u := rot
      exact (show q = .update x i from issued) ▸ mem
    | _ => rw [eq] at rot; contradiction

namespace Live.Series

variable {D : Data Bool Ω P n} {st : State Bool Ω P} {qs : List (Query Bool)}
  {zs : List (Bool × Snapshot Bool P)} {k : Nat} {y : Sample Bool P} {i j : Nat} {x : Bool}

theorem author_of_rotation (hi : i ∈ y.seen) (rot : (y.net.msg i).Rotates x) :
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

theorem Recorded.ordered (h : Recorded (D.sample st) k qs zs) (x : Bool) :
    OrderedRotations (D.sample st).net.dag qs x := by
  intro i j hi hj
  obtain ⟨im, ir⟩ := h.rotates _ _ hi
  obtain ⟨jm, jr⟩ := h.rotates _ _ hj
  have eq := (author_of_rotation im ir).trans (author_of_rotation jm jr).symm
  rcases lt_trichotomy i j with lt | eq | gt
  · exact .inl (Finset.mem_insert_of_mem (ordered_at im jm lt eq))
  · exact .inl (Finset.mem_insert.mpr (.inl eq))
  · exact .inr (Finset.mem_insert_of_mem (ordered_at jm im gt eq.symm))

variable (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    {tail : Fork.Tail P n} {s : View} {z : Snapshot Bool P}

theorem rotations_open (ok : PolicyOpen tail) :
    let y := D.controller.final (player tail) k w ω
    RecordsRotations y.net (D.controller.source.game.run (player tail) k w ω).log y.seen :=
  fun i hi u ↦ ⟨fun h ↦ ((recorded D k ω w ok).rotates u i h).2,
    D.publishes.rotated _ k ω w i hi u⟩

theorem ordered_open (ok : PolicyOpen tail) (x : Bool) :
    OrderedRotations (D.controller.final (player tail) k w ω).net.dag
      (D.controller.source.game.run (player tail) k w ω).log x :=
  (recorded D k ω w ok).ordered (D := D) x

theorem archive_record (ok : PolicyOpen tail)
    (hx : Query.compromise x s ∈ (D.controller.source.game.run (player tail) k w ω).log) :
    let y := D.controller.final (player tail) k w ω
    ArchiveRecord y.net y.seen (D.controller.source.game.run (player tail) k w ω).log x s := by
  obtain ⟨snap, mem, rfl⟩ := (snapshots_iff D k ω w _ _ _).mp hx
  have wallet := (recorded D k ω w ok).wallet x snap mem
  exact ⟨hx, wallet.subset, wallet.closed, rotations_open D k ω w ok, ordered_open D k ω w ok x,
    fun _ _ ↦ (final_ledger_open D k ω w ok).initBefore⟩

theorem snapshot_recorded (ok : PolicyOpen tail)
    (answer : (x, z) ∈ snapshots D k ω w (player tail)) :
    let y := D.controller.final (player tail) k w ω
    WalletAt y k x z ∧
      ArchiveRecord y.net y.seen (D.controller.source.game.run (player tail) k w ω).log x z.seen :=
  ⟨(recorded D k ω w ok).wallet _ _ answer,
    archive_record D k ω w ok ((snapshots_iff D k ω w _ _ _).mpr ⟨_, answer, rfl⟩)⟩

theorem snapshots_open (ok : PolicyOpen tail)
    (seen : ∀ u s, Query.compromise u s ∈ (D.controller.source.game.run (player tail) k w ω).log →
      ∃ i ∈ s, IsUpdate (D.controller.source.game.run (player tail) k w ω).log i) :
    let y := D.controller.final (player tail) k w ω
    Snapshots y.net (D.controller.source.game.run (player tail) k w ω).log y.seen :=
  ⟨fun _ _ h ↦ (archive_record D k ω w ok h).subset,
    fun _ _ h ↦ (archive_record D k ω w ok h).closed, rotations_open D k ω w ok,
    ordered_open D k ω w ok, seen, fun _ _ _ ↦ (final_ledger_open D k ω w ok).initBefore⟩

end Live.Series
end Proofs.BeeKEM.Security
