module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunCover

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

open Timing (counter)
open Turns (segment positive_segment)

variable {s : View}

theorem same_snapshot (free : Disjoint W (bans k t b))
    (leak : Query.compromise b s ∈ t.log) (pos : 0 < r) (bad : r ∈ segment k t s b) :
    prev W (counter t.log s b) = prev W r := by
  obtain ⟨low,high⟩ := mem_Ioc.mp ((positive_segment pos).mp bad)
  refine prev_same high fun u hu gt ↦ lt_of_not_ge fun le ↦ disjoint_left.mp free hu ?_
  exact mem_bans.mpr ⟨s,leak,(positive_segment (pos.trans gt)).mpr
    (mem_Ioc.mpr ⟨low.trans gt,le⟩)⟩

def counters (t : Transcript (User m)) :=
  (Scan.leaks t.log).toFinset.image fun p ↦ (p.1,counter t.log p.2 p.1)

theorem in_counters (leak : Query.compromise b s ∈ t.log) :
    (b,counter t.log s b) ∈ counters t :=
  mem_image.mpr ⟨(b,s),List.mem_toFinset.mpr (Scan.mem_leaks.mpr leak),rfl⟩

def invoice (V D : User m → Finset Nat) (p : User m × Nat) :=
  (p.1,if (gaps (V p.1) (D p.1)).Nonempty then prev (V p.1) p.2 else 0)

theorem price_counters (full : Online.Cuts.Full hh k i t) (run : Replay.RealLog q hh k t) :
    price hh k i t ≤ (counters t).card := by
  let V := want hh i t
  let D := forbidden q k t
  have free := (Turns.outside_iff run.log).mp ((TracePlan.full_iff hh).mp full).2
  have sub : keys V D ⊆ (counters t).image (invoice V D) := by
    rintro ⟨b,l⟩ mem
    have job := mem_keys.mp mem
    unfold jobs at job
    split at job
    · rename_i ne
      obtain ⟨r,hr,rfl⟩ := mem_image.mp job
      obtain ⟨hr,pos,_⟩ := mem_filter.mp hr
      obtain ⟨s,leak,bad⟩ := mem_bans.mp (mem_inter.mp hr).1
      refine mem_image.mpr ⟨_,in_counters leak,?_⟩
      simp only [invoice,ite_eq_left ne,Prod.mk.injEq,true_and]
      exact same_snapshot (free b) leak pos bad
    rename_i empty
    obtain ⟨r,hr,rfl⟩ := mem_image.mp job
    obtain ⟨s,leak,_⟩ := mem_bans.mp (mem_inter.mp hr).1
    exact mem_image.mpr ⟨_,in_counters leak,by simp only [invoice,ite_eq_right empty]⟩
  exact (card_le_card sub).trans card_image_le

theorem price_snapshots (full : Online.Cuts.Full hh k i t) (run : Replay.RealLog q hh k t) :
    price hh k i t ≤ (Scan.leaks t.log).toFinset.card :=
  (price_counters full run).trans card_image_le

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
