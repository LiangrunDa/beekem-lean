module

public import Proofs.BeeKEM.PPT.Frontier.BeaconFees

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon

open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Finset

variable {M Q h k : Nat} {t : Transcript (User M)} {hh : 0 < h} {i : Wide.Slot Q}

noncomputable def available (Q : Nat) (t : Transcript (User M)) : Mask M Q :=
  ⟨free t,fun _ ↦ true⟩

theorem owed_eq (Q k : Nat) (t : Transcript (User M)) :
    owed Q k t = RunBook.Restriction.blocked (available Q t) k t := by
  funext b
  ext r
  rw [owed,mem_filter,RunBook.forbidden,mem_inter,RunBook.Restriction.blocked,mem_inter]
  constructor
  · rintro ⟨⟨ban,mem⟩,ok⟩
    refine ⟨ban,Turns.mem_demand.mpr ?_⟩
    rcases Turns.mem_demand.mp mem with ⟨_,rfl⟩ | ⟨j,_,rot,rfl⟩
    · exact .inl ⟨ok.resolve_left (not_not.mpr rfl),rfl⟩
    exact .inr ⟨j,rfl,rot,rfl⟩
  rintro ⟨ban,mem⟩
  refine ⟨⟨ban,RunBook.present_of mem⟩,?_⟩
  rcases Turns.mem_demand.mp mem with ⟨on,rfl⟩ | ⟨_,_,rot,rfl⟩
  · exact .inr on
  exact .inl (Turns.pos_at rot).ne'

theorem price_eq (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :
    price hh k i t = RunBook.Restriction.price (available Q t) hh k i t := by
  rw [price,owed_eq]
  rfl

theorem sub_available (lo : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (full : Cuts.Full hh k i t) :
    Neighborhood.Sub (TracePlan.required hh i t).leaves (available Q t) := by
  refine ⟨fun b on ↦ (free_iff t b).mpr ?_,fun _ _ ↦ rfl⟩
  rintro ⟨s,leak⟩
  have zero : 0 ∈ RunBook.forbidden Q k t b := by
    rw [RunBook.forbidden_eq run]
    refine Turns.mem_bans.mpr ⟨s,List.takeWhile_subset Before.quiet leak,Turns.zero_segment.mpr ?_⟩
    rw [Turns.zero_of_blind (Before.no_update run leak)]
    exact Nat.lt_of_lt_of_le lo (Nat.le_add_left ..)
  exact disjoint_left.mp ((RunBook.full_iff run hit).mp full b)
    (Turns.mem_demand.mpr (.inl ⟨on,rfl⟩)) zero

theorem exact_price (d : Nat) (lo : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) :
    (∃ C : RunBook.Word M Q d,
      Covers (After.restrict (free t) ((RunBook.chart Q (RunBook.denies C)).policy.atLog t))
        hh k i t) ↔ Cuts.Full hh k i t ∧ price hh k i t ≤ d := by
  change (∃ C : RunBook.Word M Q d,
    Covers (RunBook.Restriction.result (available Q t) C t) hh k i t) ↔ _
  rw [RunBook.Restriction.exact_price run hit,price_eq]
  exact and_iff_right_of_imp fun ok ↦ sub_available lo run hit ok.1

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon
