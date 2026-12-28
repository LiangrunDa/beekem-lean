module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionProject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains extract)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {a b u : Coord m q}
    {c : Seed m q h} {M N : Profile m q} {k R W : Nat} {hh : 0 < h}
    {L J : Finset (Coord m q)}

open Origin

def Graded (c : Seed m q h) : Prop :=
  (∀ i, 1 < (c.2 i).val → ∀ b, c.1 b = true) ∧
    ∀ j i, j < i → (c.2 i).val ≤ (c.2 j).val + 1

theorem Graded.marks (grade : Graded c) {d : Nat} {dst : Address m q h}
    (low : Lineage.altitude dst ≤ d) (earlier : old i dst) (used : d+1 < (c.2 i).val) :
    (asProfile c).mark dst = true := by
  rcases dst with b | spare | ⟨j,l⟩
  · exact grade.1 i (by omega) b
  · rfl
  have high := grade.2 j i earlier
  change l.val ≤ d at low
  exact decide_eq_true (show l.val < (c.2 j).val by omega)

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P}

theorem peer_altitude (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    {op l : Nat} {u : User m} {τ : Tape P} {p : P.PK} {dst : Address m q h}
    (mem : op ∈ v.seen) (sent : v.ops op = .update u τ)
    (lt : l < (v.net.materialize (v.net.dag.past op)).depth)
    (peer : p ∈ layerPeers (v.net.materialize (v.net.dag.past op)) u τ l) (key : table x dst = p) :
    Lineage.altitude dst ≤ l := by
  obtain ⟨s,src,low⟩ := peer_input v.closed v.honest mem lt peer
  obtain ⟨a,place,hit⟩ := alloc.lookup (src.issued v.closed mem sent lt)
  have same : dst = a := inj (key.trans hit.symm)
  rw [same,Lineage.altitude_of_place place]
  exact low

theorem Graded.sources (grade : Graded c) (alloc : Allocated hh x v)
    (inj : Function.Injective (table x)) : (asProfile c).Sources x v := by
  intro op mem u τ sent tree j lt on p peer
  have focus := Ancestor.focus v.honest mem sent lt
  obtain ⟨dst,older,_,key⟩ := (alloc.inputs mem sent lt focus).2 p peer
  exact ⟨dst,older,grade.marks (peer_altitude alloc inj mem sent lt peer key) older on,key⟩

theorem Graded.valid (grade : Graded c) (run : Replay.RealLog q hh k t) :
    (Evidence.byLog q h 0 t).Valid (asProfile c) := by
  cases run with
  | mk K e f x y w B budget room inj =>
    have alloc := allocated_derived hh K e f k x y w B budget room
    exact (TracePlan.observed_iff hh K e f k x y w B budget room inj).mpr
      ⟨grade.sources alloc inj,Profile.outside_zero _ _⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
