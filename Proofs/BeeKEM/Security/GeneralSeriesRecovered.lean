module

public import Proofs.BeeKEM.Security.GeneralSeriesCovered

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite} {n : Nat}

def recovered (guess : Fork.Judge P n) : Fork.Tail P n :=
  fun h ↦
    .ask (.compromise true) fun held ↦
    .ask (.update false) fun left ↦
    .ask (.update true) fun right ↦
    .ask (.deliver true 1 false) fun received ↦
    let history := h ++ [held, left, right, received]
    if gotPeer false (.deliver true 1 false) received then
      .ask (.update false) fun publication ↦
      match publication with
      | .inl (.published c entry) =>
        .ask (.challenge false c) fun key ↦
          .stop (guess (history ++ [.inl (.published c entry), key]))
      | other => .stop (guess (history ++ [other]))
    else .stop (guess history)

theorem recovered_policy (guess : Fork.Judge P n) : PolicyOpen (recovered guess) := by
  intro history
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun received ↦ ?_⟩⟩⟩⟩
  dsimp only
  split
  · refine ⟨trivial, ?_⟩
    rintro (reply | _)
    · cases reply with
      | published => exact ⟨trivial, fun _ ↦ trivial⟩
      | _ => trivial
    · trivial
  · trivial

theorem recovered_bound (guess : Fork.Judge P n) : Game.QueryBound (player (recovered guess)) 9 := by
  apply query_bound (q := 6)
  intro history
  simp only [recovered, Strategy.Within]
  intro _ _ _ received
  split
  · rintro (reply | _)
    · cases reply with
      | published => exact fun _ ↦ trivial
      | _ => trivial
    · trivial
  · trivial

theorem recovered_sole (guess : Fork.Judge P n) : Sole false (player (recovered guess)) := by
  intro hello
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ?_⟩⟩⟩
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun received ↦ ?_⟩⟩⟩⟩
  dsimp only
  split
  · refine ⟨trivial, ?_⟩
    rintro (reply | _)
    · cases reply with
      | published => exact ⟨rfl, fun _ ↦ trivial⟩
      | _ => trivial
    · trivial
  · trivial

theorem recovered_audited (guess : Fork.Judge P n) : Audited false (recovered guess) := by
  intro history
  simp only [recovered, Counters.Accepts]
  intro _ _ _ received
  split
  · rename_i seen
    rintro (reply | _)
    · cases reply <;>
        simp [Counters.Accepts, Counters.next, Counters.start, Counters.unlisted,
          Counters.published, seen]
    · simp [Counters.Accepts, Counters.next, Counters.start, Counters.unlisted]
  · simp [Counters.Accepts, Counters.next, Counters.start, Counters.unlisted]

theorem recovered_covered (guess : Fork.Judge P n) : ∀ u, CoveredQueries u (recovered guess)
  | false => .inr (.inr (.inr (recovered_audited guess)))
  | true => .inr (.inr (.inl (recovered_sole guess)))

end Proofs.BeeKEM.Security.Live.Series
