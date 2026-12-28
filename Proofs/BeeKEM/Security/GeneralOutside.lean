module

public import Proofs.BeeKEM.Security.GeneralWideSegment

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} {n k c r i j : Nat} {N : Network U P}
  {s : View} {x : U} {qs : List (Query U)}

def Outside (qs : List (Query U)) (k r c : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → c ∉ s →
    ∀ i ∈ s, Query.update x i ∈ qs → r < i → i ≤ c →
      k ≤ ((Security.rotations qs s x).filter (i < ·)).card

theorem Outside.of_early (ok : ∀ x s, Query.compromise x s ∈ qs → Early qs s x r ∨ c ∈ s) :
    Outside qs k r c := by
  intro x s leak missing i hi rot late _
  exact (late.not_ge ((ok x s leak).resolve_right missing i hi rot)).elim

theorem Outside.of_gap (ok : ∀ x s, Query.compromise x s ∈ qs → c ∉ s →
    ∀ i ∈ s, Query.update x i ∈ qs → i ≤ r ∨ c < i) : Outside qs k r c := by
  intro x s leak missing i hi rot late le
  exact ((ok x s leak missing i hi rot).elim late.not_ge le.not_gt).elim

theorem Outside.zero (qs : List (Query U)) (r c : Nat) : Outside qs 0 r c :=
  fun _ _ _ _ _ _ _ _ _ ↦ Nat.zero_le _

theorem Outside.mono (ok : Outside qs k r c) (le : r ≤ j) : Outside qs k j c :=
  fun x s leak missing i hi rot late ↦ ok x s leak missing i hi rot (le.trans_lt late)

theorem Window.outside (ok : Window qs k c) (r : Nat) : Outside qs k r c := by
  intro x s leak missing i _ _ _ small
  obtain ⟨j, le, _, ⟨_, seen⟩ | enough⟩ := ok x s leak
  · contradiction
  · refine enough.trans (Finset.card_le_card ?_)
    intro e he
    obtain ⟨mem, late⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mem, (small.trans le).trans_lt late⟩

variable [DecidableEq U]

theorem AfterCut.rotation_kept (after : AfterCut N s x k r)
    (kept : Retained N s x k (some i)) : r < i := by
  rcases kept with ⟨bad, _⟩ | ⟨idx, mem, same⟩
  · contradiction
  obtain rfl := entry_some same
  have small := (mem_newest (issued_of_kept mem)).mp mem
  have pos := (Nat.zero_le _).trans_lt small
  obtain ⟨_, f, strict, events, first⟩ := after pos
  by_contra! le
  have sub : Finset.univ.image (Nat.succ ∘ f) ⊆ (N.issued s x).filter (i+1 < ·) := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hj, rot⟩ := events j
    have late := first.trans_le (strict.monotone (show (⟨0, pos⟩ : Fin k) ≤ j from Nat.zero_le _))
    exact Finset.mem_filter.mpr ⟨issued_succ_iff.mpr ⟨hj, .inr rot⟩,
      Nat.succ_lt_succ (le.trans_lt late)⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (Nat.succ_injective.comp strict.injective),
    Finset.card_univ, Fintype.card_fin] at bound
  exact small.not_ge bound

variable {a : U} {ctr : Nat} {z : Snapshot U P} {p : P.PK}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n))

theorem held_outside (safe : let t := D.controller.source.game.run A k w ω
      BeePred t.dag k t.log)
    (challenge : Query.challenge a ctr c ∈ (D.controller.source.game.run A k w ω).log)
    (up : IsUpdate (D.controller.source.game.run A k w ω).log c)
    (ok : Outside (D.controller.source.game.run A k w ω).log k r c)
    (answer : (x, z) ∈ snapshots D k ω w A) (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    p = D.initial ω.1 x ∨ ∃ i ∈ y.seen, (i ≤ r ∨ c < i) ∧
      (y.net.msg i).Rotates x ∧ p = (D.tape ω.1 x i).key 0 := by
  let y := D.controller.final A k w ω
  obtain ⟨_ | i, used, key, kept⟩ := held_source D k ω w A answer hp
  · exact .inl key
  refine .inr ⟨i, used.1, ?_, used.2, key⟩
  by_cases seen : c ∈ z.seen
  · exact .inr ((cut_received D k ω w A safe challenge up answer seen le_rfl).rotation_kept kept)
  by_cases early : i ≤ r
  · exact .inl early
  refine .inr (lt_of_not_ge fun le ↦ ?_)
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  have count := ok x z.seen logged seen i kept.seen
    (D.publishes.rotated A k ω w i used.1 x used.2) (lt_of_not_ge early) le
  have sub := ((recorded D k ω w A).capture x z answer).subset
  have after : AfterCut y.net z.seen x k i := by
    apply AfterCut.of_count _ count
    intro j hj u
    have actual := rotations D k ω w A j (sub hj) u
    exact ⟨fun event ↦ actual.mp (operationLog.update.mpr ⟨event, sub hj⟩),
      fun rot ↦ (operationLog.update.mp (actual.mpr rot)).1⟩
  exact (Nat.lt_irrefl i) (after.rotation_kept kept)

end Proofs.BeeKEM.Security.Live.Archive
