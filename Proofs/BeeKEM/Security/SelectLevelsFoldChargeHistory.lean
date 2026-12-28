module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Timing (counter)
open Turns (atSlot want bans needs)
open TracePlan (required)
open LeafChoice (exposed)

variable {hh : 0 < h} {k l r e : Nat} {i j : Slot q} {t : Transcript (User m)}
    {b c : User m} {s v : View}

def raised (E : Finset (User m)) (hh : 0 < h) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) :=
  (keys (want hh i t) (bans k t)).filter fun p ↦ p.1 ∈ E ∧ 0 < p.2

def history (E : Finset (User m)) (i : Slot q) (t : Transcript (User m)) :=
  E.biUnion fun b ↦ Scan.personalEvents t.log (earlier i t) b

theorem history_le (E : Finset (User m)) (i : Slot q) (t : Transcript (User m)) :
    (history E i t).card ≤ (earlier i t).card := by
  apply card_le_card
  intro u hu
  obtain ⟨b,_,mem⟩ := mem_biUnion.mp hu
  exact (Scan.mem_personalEvents.mp mem).1

theorem earlier_le (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (earlier i t).card ≤ i.val := by
  have sub : earlier i t ⊆ Ioc 0 i.val := by
    intro u hu
    exact mem_Ioc.mpr ⟨run.log.toActual.past _ (Nat.succ_pos _) hit.2.2 u hu,
      Nat.le_of_lt_succ (t.dag.ranked hu)⟩
  simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card sub

theorem raised_mul (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (E : Finset (User m)) :
    (raised E hh k i t).card * (k+1) ≤ (history E i t).card := by
  let U := raised E hh k i t
  have sub : U.biUnion (zone hh i t) ⊆ history E i t := by
    intro u mem
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp mem
    exact mem_biUnion.mpr ⟨p.1,(mem_filter.mp hp).2.1,(mem_filter.mp he).1⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion (zones_disjoint run hit U)]
  have sum : ∑ _p ∈ U, (k+1) = U.card * (k+1) := by simp
  rw [← sum]
  refine sum_le_sum ?_
  rintro ⟨b,l⟩ mem
  obtain ⟨key,_,pos⟩ := mem_filter.mp mem
  exact positive_zone run hit full (mem_keys.mp key) pos

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
