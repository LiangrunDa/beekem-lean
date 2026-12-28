module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Subview

variable {i j l : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k : Nat}
    {a : Coord m q} {x b : User m} {c e d r w n : Nat}

open Proximity.Departures

variable {v : BeeKEM.Sample (User m) P} {s : View}
    (log : Roster.Aligned v t.dag t.log)
include log

theorem prior_iff (sub : s ⊆ v.seen) (hc : c ∈ s) :
    PriorInvite v.net v.ops s c b ↔ Prior t s c b := by
  constructor
  · rintro ⟨a,ha,ac,auth,co,y,add,rem,free⟩
    refine ⟨a,ha,ac,(issuer_iff log (sub ha) add).mp auth,by rwa [← log.graph],
      y,(joins_iff log (sub ha)).mp add,(leaves_iff log (sub hc)).mp rem,?_⟩
    exact fun e he ae ec ↦ mt (leaves_iff log (sub he)).mpr (free _ he ae ec)
  rintro ⟨a,ha,ac,auth,co,y,add,rem,free⟩
  have added := (joins_iff log (sub ha)).mpr add
  refine ⟨a,ha,ac,(issuer_iff log (sub ha) added).mpr auth,by rwa [log.graph],
    y,added,(leaves_iff log (sub hc)).mpr rem,?_⟩
  exact fun e he ae ec ↦ mt (leaves_iff log (sub he)).mp (free _ he ae ec)

variable (mem : i.val+1 ∈ v.seen)
include mem

local notation "view" => v.net.dag.atEvent (i.val+1)

theorem invites_eq : pairs v.net v.ops univ (view) = invites i t := by
  classical
  ext ⟨c,b⟩
  rw [mem_pairs,invites,mem_filter,mem_product,← remove_eq log mem,and_assoc,← log.graph]
  exact and_congr_right fun hc ↦ and_congr Iff.rfl
    (prior_iff log (v.net.dag.event_subset v.closed mem) (mem_removed.mp hc).1)

theorem tally_eq : tally i t = rank v.net v.ops univ (view) := by
  rw [tally,rank,remove_eq log mem,invites_eq log mem]

theorem tally_bound : tally i t ≤ (departures i t).card * (people i t).card := by
  have pool := people_within log mem
  have sub := v.net.dag.event_subset v.closed mem
  have cl := v.net.dag.event_closed (i.val+1)
  have inc : pairs v.net v.ops univ (view) ⊆ pairs v.net v.ops (people i t) (view) := by
    rintro ⟨c,u⟩ hit
    obtain ⟨hc,_,ok⟩ := mem_pairs.mp hit
    refine mem_pairs.mpr ⟨hc,?_,ok⟩
    obtain ⟨a,ha,_,eq,_⟩ := ok
    exact eq ▸ pool.author v.honest sub cl ha
  rw [tally_eq log mem,← remove_eq log mem]
  exact (Nat.add_le_add (le_refl _) (card_le_card inc)).trans
    (rank_bound v.honest sub cl pool)

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
