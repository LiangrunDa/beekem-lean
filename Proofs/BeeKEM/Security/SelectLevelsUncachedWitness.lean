module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Neighborhood (Coord)
open AncestorCheck (clash)
open Finset

variable {i j : Slot q} {t : Transcript (User m)} {x : User m} {s : View}

open Lineage (leafAddress)
open HeaderLog (Equality Faithful label)

variable {same : Equality m q h} {a : Coord m q}

def Witness (hh : 0 < h) (K : Keys P) (fill : P.SK) (k b : Nat) (i : Slot q)
    (seed : Draw P m q h) (t : Transcript (User m)) :=
  let same := HeaderLog.equalities (table seed)
  b < width hh same k i t ∧
    ∃ a ∈ flags hh same k i t, K.sk (key hh seed a) ≠ fill

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (seed : Draw P m q h)
    {p : P.PK}

local notation "D" => generate m q h hh K e

variable (f : Transform (Draw P m q h) n) (k : Nat) (w : Nat → Bool)
    (y : Nat → Bits n) (A : Veil.Player (User m) P n) (i : Slot q)

local notation "tapeLog" => Game.run (Source.game (Data.derived D f)) A k w (seed,y)

variable (fill : P.SK) {b r : Nat}

local notation "withKeys" r => Game.run (Source.game (Data.derived D f))
  (player fill (i.val+1) k r A) k w (seed,y)

theorem located (ok : Faithful same (table seed))
    (atp : (trace (i.val+1) D f k (seed,y) w A).eraseDups[b]? = some p) :
    b < width hh same k i (tapeLog) ∧
      ∃ a ∈ flags hh same k i (tapeLog), key hh seed a = p := by
  constructor
  · rw [← distinct_count hh K e seed f k w y A i ok]
    exact (List.getElem?_eq_some_iff.mp atp).choose
  apply mem_image.mp
  rw [← trace_image hh K e seed f k w y A i ok,List.mem_toFinset]
  exact List.mem_eraseDups.mp (List.mem_of_getElem? atp)

theorem common_origin (ok : Faithful same (table seed))
    (ne : (withKeys (b+1)) ≠ (withKeys b)) :
    ∃ p, (trace (i.val+1) D f k (seed,y) w A).eraseDups[b]? = some p ∧
      K.sk p ≠ fill ∧ ∀ r, b ≤ r →
        b < width hh same k i (withKeys r) ∧
          ∃ a ∈ flags hh same k i (withKeys r), key hh seed a = p := by
  obtain ⟨p,atp,real⟩ := pivotal fill (i.val+1) D f k (seed,y) w A b ne
  refine ⟨p,atp,real,fun r le ↦ located hh K e seed f k w y _ i ok ?_⟩
  exact (common_key fill (i.val+1) D f k (seed,y) w A le).trans atp

theorem witness (ne : (withKeys (b+1)) ≠ (withKeys b)) (le : b ≤ r) :
    Witness hh K fill k b i seed (Public.visible (withKeys r)) := by
  obtain ⟨p,_,real,all⟩ := common_origin hh K e seed f k w y A i fill
    (HeaderLog.equalities_faithful (table seed)) ne
  obtain ⟨big,a,mem,rfl⟩ := all r le
  exact ⟨big,a,mem,real⟩

theorem short (lim : Game.QueryBound A (q+1)) (le : quota m i ≤ b)
    (hit : Screen.Accept k i.val (withKeys r)) :
    ¬ Witness hh K fill k b i seed (Public.visible (withKeys r)) := by
  intro yes
  have cap := cost_on_accept hh K e seed f k w y _ i (query fill _ _ r lim) hit
  rw [trace_card hh K e seed f k w y _ i (HeaderLog.equalities_faithful (table seed))] at cap
  exact yes.1.not_ge (cap.trans le)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
