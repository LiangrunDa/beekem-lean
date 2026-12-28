module

public import Proofs.BeeKEM.Security.GeneralLiveCut
public import Proofs.BeeKEM.Security.LiveDerivedAdapt
public import Proofs.BeeKEM.Security.WideScore
public import Proofs.BeeKEM.Security.GeneralSeriesRegister

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h ctr : Nat} {a : User m}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m) (i : Slot q)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "ys" => Data.derivedFinal D f A k w ω
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω
local notation "zs" => Archive.snapshots D k ω w B

theorem held_after_cut (queries : Game.QueryBound A (q+1))
    (early : ∀ x z, (x,z) ∈ zs → Archive.EarlierAdds (ys).net z.seen x (i.val+1))
    (after : ∀ x z, (x,z) ∈ zs → Archive.AfterCut (ys).net z.seen x k (i.val+1)) :
    ∀ x z, (x,z) ∈ zs → ∀ p ∈ z.held.map Prod.fst,
      ∃ j : Slot q, i < j ∧ table ω.1 (focus j ⟨0, hh⟩) = p := by
  rw [Data.adapt_final] at early after
  intro x z answer p hp
  obtain ⟨op, mem, lt, _, value⟩ := Archive.held_after_cut_local D k ω w B answer
    (early x z answer) (after x z answer) hp
  have limit := (D).numbered.operation_le ((D).adapt_bound f k ω.1 w queries) k ω w op mem
  refine ⟨Repeated.slot q op, ?_, ?_⟩
  · rw [Fin.lt_def, Repeated.slot_val limit]
    omega
  · simpa only [generate, tape, dite_eq_left hh] using value.symm

theorem held_after_received (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (received : ∀ x z, (x,z) ∈ zs → i.val+1 ∈ z.seen)
    (early : ∀ x z, (x,z) ∈ zs → Archive.EarlierAdds (ys).net z.seen x (i.val+1)) :
    ∀ x z, (x,z) ∈ zs → ∀ p ∈ z.held.map Prod.fst,
      ∃ j : Slot q, i < j ∧ table ω.1 (focus j ⟨0, hh⟩) = p := by
  apply held_after_cut hh K e f k ω w A i queries early
  rw [Data.adapt_run] at safe challenge up
  rw [Data.adapt_final]
  exact fun x z answer ↦ Archive.cut_received D k ω w B safe challenge up answer
    (received x z answer) le_rfl

theorem held_after_challenge (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (received : ∀ x z, (x,z) ∈ zs → i.val+1 ∈ z.seen)
    (enrolled : ∀ x z, (x,z) ∈ zs → Archive.EnrolledFirst (ys).net (ys).seen x) :
    ∀ x z, (x,z) ∈ zs → ∀ p ∈ z.held.map Prod.fst,
      ∃ j : Slot q, i < j ∧ table ω.1 (focus j ⟨0, hh⟩) = p := by
  apply held_after_received hh K e f k ω w A i queries safe challenge up received
  rw [Data.adapt_final] at enrolled ⊢
  exact fun x z answer ↦ .of_enrolled (enrolled x z answer)
    ((Archive.recorded D k ω w B).capture x z answer).subset

end Proofs.BeeKEM.Security.Live.Wide
