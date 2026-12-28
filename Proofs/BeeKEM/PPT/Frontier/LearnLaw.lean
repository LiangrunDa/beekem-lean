module

public import Proofs.BeeKEM.PPT.Frontier.LearnAlign

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {P : Suite} {m q h n : Nat}
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (pad : Bits n) (i : Wide.Slot q)

def observed (b : Bool) (s : Plain.Reserve P n m q h) : Transcript (User m) :=
  let x := Levels.adjust (blank m q) s.1.1.1
  Screen.view (generate m q h hh K e) f k (A (Derived.tags x)) x
    (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend s.1.1.2 pad))

section
variable {hh K e f k A pad i}

theorem observed_real {b : Bool} {s : Plain.Reserve P n m q h}
    (lim : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Levels.Replay.RealLog q hh k (observed hh K e f k A pad i b s) := by
  let x := Levels.adjust (blank m q) s.1.1.1
  let D := generate m q h hh K e
  let u := ReadTree.cut (FlexEnd.At.cut i b) (Position.extend s.1.1.2 pad)
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) D f k (A (Derived.tags x)) x u
  change Levels.Replay.RealLog q hh k (Screen.view D f k (A (Derived.tags x)) x u)
  rw [eq]
  exact Replay.Script.derived hh room D f k (x,y) (fun _ ↦ false) _ (lim _)

end

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem event_law (S : Sources P Unit) (b : Bool) (E : Transcript (User m) → Prop) :
    (law (draws S m q h) (uniform n)).real {w | E (Groups.outcome hh K e f k A i b w)} =
    (Plain.reserve S n m q h).real {s | E (observed hh K e f k A pad i b s)} := by
  let μ := draws S m q h
  let ν := Position.block (uniform n) (q+1)
  let c := FlexEnd.At.cut i b
  let F := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    E (Screen.view (generate m q h hh K e) f k (A (Derived.tags w.1)) w.1
      (ReadTree.cut c (Position.extend w.2 pad)))}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod ν) :=
    measurePreserving_fst
  have keep := (Levels.adjust_preserving (blank m q) S h).prod (MeasurePreserving.id ν)
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : {w | E (Groups.outcome hh K e f k A i b w)} =
      Prod.map id (Position.restrict (q+1)) ⁻¹' F := by
    ext w
    have le : c ≤ q+1 := by
      have := i.isLt
      unfold c FlexEnd.At.cut
      split <;> omega
    have same : ReadTree.cut c (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut c w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [F,Set.mem_ofPred_eq,Set.mem_preimage,Prod.map,id_eq,same]
    rfl
  rw [pre]
  have meas : NullMeasurableSet F (μ.prod ν) := (Set.to_countable F).measurableSet.nullMeasurableSet
  exact (read.measureReal_preimage meas).trans
    ((keep.comp (fst.comp drop)).measureReal_preimage meas).symm

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
