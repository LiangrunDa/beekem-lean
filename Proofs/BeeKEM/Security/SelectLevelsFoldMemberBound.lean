module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMemberIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

variable {S : Finset (User m)} (log : Roster.Aligned v t.dag t.log)
    (sub : s ⊆ v.seen) (pool : Within v.net s S)

def indices (v : BeeKEM.Sample (User m) P) (t : Transcript (User m)) (s : View)
    (S : Finset (User m)) :=
  (insert 0 (invitations t s)).biUnion fun d ↦ (S.erase (receiver v t d)).image (Prod.mk d)

include log sub pool

theorem receiver_mem (on : d ∈ insert 0 (invitations t s)) : receiver v t d ∈ S := by
  by_cases zero : d = 0
  · rw [receiver,ite_eq_left zero]
    exact pool.creator
  obtain ⟨seen,x,add⟩ := invited.mp ((mem_insert.mp on).resolve_left zero)
  rw [receiver,ite_eq_right zero,add]
  exact pool.join d seen x ((joins_iff log (sub seen)).mpr add)

theorem indices_bound :
    (indices v t s S).card ≤ ((invitations t s).card+1) * (S.card-1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (S.card-1) (card_insert_le 0 (invitations t s)))
  apply card_biUnion_le_card_mul
  intro d hd
  exact card_image_le.trans (card_erase_of_mem (receiver_mem log sub pool hd)).le

theorem removal_bound (auth : Authored v.net v.ops v.seen) (closed : v.net.dag.Closed s) :
    (removals t s).card ≤ ((invitations t s).card+1) * (S.card-1) := by
  refine le_trans (card_le_card_of_injOn (index v t) ?_ (index_injective log auth sub))
    (indices_bound log sub pool)
  intro j hj
  obtain ⟨mem,b,del⟩ := removed_at.mp hj
  obtain ⟨who,atj⟩ := entry_facts log (sub mem) del
  have e : entry t j ∈ insert 0 (invitations t s) := by
    rcases atj with zero|on
    · exact mem_insert.mpr (.inl zero)
    obtain ⟨past,added⟩ := invited.mp on
    rw [← log.graph] at past
    exact mem_insert_of_mem (invited.mpr ⟨closed _ mem past,added⟩)
  apply mem_biUnion.mpr
  refine ⟨entry t j,e,mem_image.mpr ⟨(v.ops j).author,mem_erase.mpr ⟨?_,?_⟩,rfl⟩⟩
  · rw [who]
    exact not_self log auth (sub mem) del
  exact pool.author v.honest sub closed mem

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
