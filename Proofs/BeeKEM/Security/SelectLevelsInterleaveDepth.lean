module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links TracePlan
open Lineage (altitude)
open Replay.Mixed (Seed encode)

variable {a b c : Address m q h} {hh : 0 < h} {k l : Nat} {i j : Slot q}
    {t : Transcript (User m)} {C D : Set (Evidence m q h)} {E : Evidence m q h}
    {M : Profile m q} {p : Names.Region m}

open Replay.Ranked (adds)

theorem depth (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    ((Evidence.byLog q h l t).inputs i).length ≤ Nat.clog 2 (adds t (i.val+1) + 2) ∧
      adds t (i.val+1) ≤ i.val := by
  cases run with
  | mk K e f x y w B budget room inj =>
    let D := generate m q h hh K e
    let v := Data.derivedFinal D f B k w (x,y)
    let tr := Public.visible (Game.run (Source.game (Data.derived D f)) B k w (x,y))
    have log : Roster.Aligned v tr.dag tr.log := Roster.aligned_derived D k (x,y) w B f
    obtain ⟨mem,u,τ,sent⟩ := Lineage.update hh K e f k x y w B i up
    obtain ⟨_,one,values⟩ := (HeaderLog.equalities_faithful (table x)).read
    have sim := HeaderLog.actual hh K e f k x y w B budget room one values
    have eq := Evidence.depth_eq (t := tr) (k := l) sim mem sent
    rw [slot_number] at eq
    have counted := Replay.Ranked.adds_eq log mem
    have many := Replay.Ranked.adds_le tr (i.val+1)
    have before := Replay.Ranked.past_lt log mem
    refine ⟨?_,many.trans (Nat.le_of_lt_succ before)⟩
    rw [Evidence.byLog_eq inj,Evidence.observe]
    exact eq.trans_le ((depth_materialize ..).trans_eq
      (congrArg (fun a ↦ Nat.clog 2 (a+2)) counted.symm))

def pool (q h : Nat) (p : Names.Region m) : Set (Evidence m q h) :=
  {E | ∃ k t, p k t ∧ Evidence.byLog q h k t = E}

theorem pool_good (real : Names.Real hh i p) : Good (pool q h p) := by
  rintro _ ⟨k,t,mem,rfl⟩
  exact regular (real k t mem).1

theorem pool_low (real : Names.Real hh i p) {A : Nat}
    (low : ∀ k t, p k t → adds t (i.val+1) ≤ A) :
    Shallow (pool q h p) i (Nat.clog 2 (A+2)) := by
  rintro _ ⟨k,t,mem,rfl⟩
  obtain ⟨run,hit⟩ := real k t mem
  exact (depth run hit.2.2).1.trans (Nat.clog_mono_right 2 (Nat.add_le_add_right (low k t mem) 2))

theorem pool_depth (real : Names.Real hh i p) :
    Shallow (pool q h p) i (Nat.clog 2 (i.val+2)) :=
  pool_low real fun k t mem ↦
    (depth (l := k) (real k t mem).1 (real k t mem).2.2.2).2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
