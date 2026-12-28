module

public import Proofs.BeeKEM.Security.GeneralCutWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

namespace Archive

variable {U Ω : Type} {P : Suite} {n i r : Nat} {s : View} {x : U}
  {qs : List (Query U)} {p : P.PK} {z : Snapshot U P}

def Early (qs : List (Query U)) (s : View) (x : U) (r : Nat) : Prop :=
  ∀ i ∈ s, Query.update x i ∈ qs → i ≤ r

theorem Early.of_view (before : ∀ i ∈ s, i ≤ r) : Early qs s x r :=
  fun i hi _ ↦ before i hi

variable [DecidableEq U] {N : Network U P} {k : Nat}

theorem Retained.seen (kept : Retained N s x k (some i)) : i ∈ s := by
  rcases kept with ⟨absurd, _⟩ | ⟨j, mem, eq⟩
  · contradiction
  obtain rfl := entry_some eq
  exact (issued_succ_iff.mp (issued_of_kept mem)).1

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n))

theorem held_before_cut (answer : (x, z) ∈ snapshots D k ω w A)
    (before : Early (D.controller.source.game.run A k w ω).log z.seen x r)
    (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    p = D.initial ω.1 x ∨ ∃ i ∈ z.seen, 0 < i ∧ i ≤ r ∧ i ∈ y.seen ∧
      (y.net.msg i).Rotates x ∧ p = (D.tape ω.1 x i).key 0 := by
  obtain ⟨_ | i, used, key, kept⟩ := held_source D k ω w A answer hp
  · exact .inl key
  · have log := D.publishes.rotated A k ω w i used.1 x used.2
    exact .inr ⟨i, kept.seen, (D.numbered.present _ _ used.1).1, before i kept.seen log,
      used.1, used.2, key⟩

end Archive

namespace Wide

variable {P : Suite} {n m q h : Nat} {x : User m} {z : Snapshot (User m) P} {p : P.PK}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m) (r : Nat)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω

theorem held_before_one (queries : Game.QueryBound A (q+1))
    (answer : (x,z) ∈ Archive.snapshots D k ω w B)
    (early : Archive.Early (run).log z.seen x r)
    (hp : p ∈ z.held.map Prod.fst) :
    table ω.1 (init x) = p ∨ ∃ j : Slot q, j.val < r ∧ table ω.1 (focus j ⟨0, hh⟩) = p := by
  rw [Data.adapt_run] at early
  rcases Archive.held_before_cut D k ω w B answer early hp with
      first | ⟨op, _, pos, le, mem, _, value⟩
  · exact .inl first.symm
  · have limit := (D).numbered.operation_le ((D).adapt_bound f k ω.1 w queries) k ω w op mem
    refine .inr ⟨Repeated.slot q op, ?_, ?_⟩
    · rw [Repeated.slot_val limit]
      omega
    · simpa only [generate, tape, dite_eq_left hh] using value.symm

theorem held_before (queries : Game.QueryBound A (q+1))
    (early : ∀ x s, Query.compromise x s ∈ (run).log → Archive.Early (run).log s x r) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      table ω.1 (init x) = p ∨ ∃ j : Slot q, j.val < r ∧ table ω.1 (focus j ⟨0, hh⟩) = p := by
  intro x z answer p hp
  refine held_before_one hh K e f k ω w A r queries answer (early x z.seen ?_) hp
  rw [Data.adapt_run]
  exact (Archive.snapshots_iff D k ω w B x z.seen).mpr ⟨z, answer, rfl⟩

theorem held_before_view (queries : Game.QueryBound A (q+1))
    (early : ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ j ∈ z.seen, j ≤ r) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      table ω.1 (init x) = p ∨ ∃ j : Slot q, j.val < r ∧ table ω.1 (focus j ⟨0, hh⟩) = p :=
  fun x z answer _ hp ↦ held_before_one hh K e f k ω w A r queries answer
    (.of_view (early x z answer)) hp

end Wide
end Proofs.BeeKEM.Security.Live
