module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunSnapshot
public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalAuthor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

variable {V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive.Ordinal (issued_le)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}

open Online.Adaptive.Ordinal (author author_of order_eq)
open TracePlan (stale extra LocalPeers)
open LeafChoice (exposed mem_exposed)

def affected (q k : Nat) (t : Transcript (User m)) :=
  univ.filter fun b ↦ (forbidden q k t b).Nonempty

theorem mem_affected : b ∈ affected q k t ↔ (forbidden q k t b).Nonempty := by
  simp only [affected,mem_filter,mem_univ,true_and]

theorem affected_subset (q k : Nat) (t : Transcript (User m)) :
    affected q k t ⊆ exposed t := by
  intro b mem
  obtain ⟨r,hr⟩ := mem_affected.mp mem
  obtain ⟨s,leak,_⟩ := mem_bans.mp (mem_inter.mp hr).1
  exact mem_exposed.mpr ⟨s,leak⟩

theorem affected_keys (V : User m → Finset Nat) :
    (keys V (forbidden q k t)).image Prod.fst = affected q k t := by
  ext b
  simp only [mem_image,Prod.exists,mem_keys,mem_affected]
  simpa [Finset.Nonempty] using (jobs_ne (W := V b) (B := forbidden q k t b))

theorem price_ge (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (affected q k t).card ≤ price hh k i t := by
  rw [← affected_keys (want hh i t)]
  exact card_image_le

theorem positive_job (job : l ∈ jobs W B) (pos : 0 < l) : l ∈ W ∧ l < roof W := by
  rcases job_cases job with ⟨u,hu,rfl⟩|⟨rfl,_⟩
  · exact ⟨prev_mem pos,prev_le.trans_lt (mem_filter.mp hu).2.2⟩
  exact (Nat.lt_irrefl 0 pos).elim

def stamp (t : Transcript (User m)) (j : Slot q) :=
  (author t j,atSlot t j (author t j))

theorem old_job (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (job : l ∈ jobs (want hh i t b) B) (pos : 0 < l) :
    (b,l) ∈ (stale hh i t).toRight.image (stamp t) := by
  obtain ⟨mem,lt⟩ := positive_job job pos
  have le : roof (want hh i t b) ≤ atSlot t i b :=
    Finset.sup_le (f := id) fun _ hu ↦ Turns.want_le run hit.2.2 hu
  rcases mem_demand.mp mem with ⟨_,rfl⟩|⟨j,on,rot,rfl⟩
  · exact (Nat.lt_irrefl 0 pos).elim
  refine mem_image.mpr ⟨j,mem_toRight.mpr ?_,by rw [stamp,author_of run rot]⟩
  by_contra no
  have recent := TracePlan.recent_of_not_stale (a := .inr j) hit.2.2 on no
  exact (lt.trans_le le).ne (order_eq run hit.2.2 rot ((TracePlan.row_recent.mp recent).2 b rot))

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
