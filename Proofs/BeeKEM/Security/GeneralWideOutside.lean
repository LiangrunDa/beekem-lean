module

public import Proofs.BeeKEM.Security.GeneralOutside

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h ctr : Nat} {a b u : User m} {τ : Tape P}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m) (i : Slot q) (r : Nat)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "Y" => Data.derivedFinal D f A k w ω
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω

theorem held_outside_cases (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (ok : Archive.Outside (run).log k r (i.val+1)) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      table ω.1 (init x) = p ∨ ∃ j : Slot q, (j.val < r ∨ i < j) ∧
        table ω.1 (focus j ⟨0, hh⟩) = p := by
  rw [Data.adapt_run] at safe challenge up ok
  intro x z answer p hp
  rcases Archive.held_outside D k ω w B safe challenge up ok answer hp with
      first | ⟨op, mem, bound, _, value⟩
  · exact .inl first.symm
  have number := (Origin.bounded D k ω w ((D).adapt_bound f k ω.1 w queries)).number mem
  refine .inr ⟨Repeated.slot q op, ?_, ?_⟩
  · rw [Fin.lt_def]
    omega
  · simpa only [generate, tape, dite_eq_left hh] using value.symm

theorem held_outside (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (ok : Archive.Outside (run).log k r (i.val+1)) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ dst : Address m q h, ¬ Origin.InSegment r (i.val+1) dst ∧ table ω.1 dst = p := by
  intro x z answer p hp
  rcases held_outside_cases hh K e f k ω w A i r queries safe challenge up ok
      x z answer p hp with first | ⟨j, gap, key⟩
  · exact ⟨init x, id, first⟩
  refine ⟨focus j ⟨0, hh⟩, ?_, key⟩
  rintro ⟨lower, upper⟩
  exact gap.elim (Nat.not_lt_of_ge lower) fun lt ↦
    (Nat.not_lt_of_ge (show i.val+1 ≤ j.val from lt)) upper

namespace Origin

theorem held_outside_off (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (ok : Archive.Outside (run).log k r (i.val+1))
    (hc : i.val+1 ∈ (Y).seen) (target : (Y).ops (i.val+1) = .update u τ)
    (recent : Archive.RecentInputs (Y).net (Y).ops (Y).seen (i.val+1) b r) :
    ∀ z, (b,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ dst : Address m q h, table ω.1 dst = p ∧ ¬ Reserved hh (Y) (i.val+1) dst := by
  rw [Data.adapt_run] at safe challenge up ok
  rw [Data.adapt_final] at hc target recent ⊢
  let y := (D).controller.final (B) k w ω
  have bound := bounded D k ω w ((D).adapt_bound f k ω.1 w queries)
  intro z answer p hp
  rcases Archive.held_outside D k ω w B safe challenge up ok answer hp with
      first | ⟨op, mem, gap, rot, value⟩
  · exact ⟨init b, first.symm, fun chosen ↦ chosen.clear bound hc target recent rfl⟩
  refine ⟨personal q hh b (some op), ?_, ?_⟩
  · exact (value.trans (personal_value hh K e ω.1 b (some op))).symm
  · intro chosen
    have used : Archive.Used y b (some op) := ⟨mem, rot⟩
    obtain ⟨idx, eq, path⟩ := (reserved_personal hh bound hc target used).mp chosen
    obtain ⟨other, inside, after, _, addr⟩ :=
      recent.after y.closed y.honest hc target path
    obtain rfl := Option.some.inj (eq.symm.trans addr)
    have le : op ≤ i.val+1 := (Finset.mem_insert.mp inside).elim Eq.le fun before ↦
      (y.net.dag.ranked before).le
    exact gap.elim after.not_ge le.not_gt

end Origin
end Proofs.BeeKEM.Security.Live.Wide
