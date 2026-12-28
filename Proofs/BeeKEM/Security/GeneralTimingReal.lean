module

public import Proofs.BeeKEM.Security.GeneralTimingOwned

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

open SingleChallenge IdealSecret

variable {m q n k r d e : Nat} {g : DAG} {qs front back : List (Query (User m))}
  {x : User m} {s : View} {i j : Slot q}

structure RealLog (g : DAG) (qs : List (Query (User m))) : Prop extends EntryLog g qs where
  time : Timeline g qs
  different : ∀ i, 0 < i → ∀ a b x, Query.add a b i ∈ qs → Query.update x i ∉ qs

variable {P : Suite} {Ω : Type} (D : Data (User m) Ω P n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Game.Player (User m) (Archive.Response (User m) P n))

theorem real_log :
    let t := D.controller.source.game.run A k w ω
    RealLog t.dag t.log := by
  refine ⟨entries D k ω w A, D.timeline k ω w A, ?_⟩
  intro i pos a b u add up
  have records := (Roster.aligned D k ω w A).records i pos
  have old := (records _).mp (Roster.add_log.mpr add)
  have fresh := (records _).mp (Roster.update_log.mpr up)
  cases old.2.symm.trans fresh.2

theorem real_log_derived (f : Transform Ω n) :
    let t := (D.derived f).game.run A k w ω
    RealLog t.dag t.log := by
  rw [Data.adapt_run]
  exact real_log D k ω w _

structure Subsequent (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View)
    (back : List (Query (User m))) (d e : Nat) : Prop where
  first : nextRotation x back = some e
  positive : 0 < e
  sent : Query.update x e ∈ back
  recorded : Query.update x e ∈ qs
  absorbed : s ⊆ g.past e
  covered : e ∈ g.atEvent d
  operation : IsUpdate back d
  challenge : Asked back d

namespace AtLeak

variable (atLeak : AtLeak g qs x s front back r)
include atLeak

theorem subsequent (point : Checkpoint qs d)
    (first : firstRecovery g qs x s = some e) (covered : e ∈ g.atEvent d) :
    Subsequent g qs x s back d e := by
  have issued := firstRecovery_spec first
  obtain ⟨later, challenge⟩ := atLeak.restored_later ⟨e, first, covered⟩ point
  exact ⟨atLeak.first_eq.symm.trans first, issued.1, (atLeak.recovery_iff.mp issued).2,
    issued.2.1, (atLeak.recovery_view issued).2, covered, later, challenge⟩

theorem received_iff (log : EntryLog g qs) (domain : Positive g (g.atEvent d)) :
    Received g qs x s d ↔ ¬ Restored g qs x s d := by
  constructor
  · rintro all ⟨l, found, prior⟩
    have recovery := firstRecovery_spec found
    exact recovery.unseen (all l prior recovery.2.1)
  · intro never l prior up
    have pos := domain.pos l prior
    apply atLeak.owned l _ pos
    exact (atLeak.update_iff.mp up).resolve_right fun later ↦
      never ((atLeak.restored_iff log).mpr ⟨l, prior, pos, later⟩)

theorem received_iff_missing (log : EntryLog g qs) (domain : Positive g (g.atEvent d))
    (first : firstRecovery g qs x s = some e) :
    Received g qs x s d ↔ e ∉ g.atEvent d := by
  rw [atLeak.received_iff log domain]
  simp [Restored, first]

theorem reached_iff (log : EntryLog g qs) (domain : Positive g (g.atEvent d))
    (first : firstRecovery g qs x s = some e) :
    e ∈ g.atEvent d ↔ NewRotation qs (g.atEvent d) x s := by
  rw [← not_iff_not, ← atLeak.received_iff_missing log domain first]
  simp [Received, NewRotation]

end AtLeak

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
