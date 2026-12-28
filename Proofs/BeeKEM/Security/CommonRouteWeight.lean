module

public import Proofs.BeeKEM.Security.CommonRouteReject
public import Proofs.BeeKEM.Security.CommonRouteEnd

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (R : Branch P m q h X) (J : X → Design m q k L M)

def branch (r : Fin L) (i : X) := cell (J i) r

def Uniform : Prop := ∀ r, Stable R (branch J r)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) (A : Derived.Tagged P n m q)

def Reads : Prop :=
  ∀ᵐ x ∂draws S m q h, ∃ use, Sound (J (R x)) use ∧ Public.Reads use (A (Derived.tags x))

noncomputable def gap (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) : ℝ :=
  diff (missed R J (generate m q h hh K e) f A S)

theorem gap_zero {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} (ok : Full R J (generate m q h hh K e) f A S) :
    gap R J S A hh K e f = 0 := by
  rw [gap, diff, zero R J _ _ A S ok, zero R J _ _ A S ok, sub_self]

section Score

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem weight (limit : ∀ t, Game.QueryBound (A t) (q+1)) (b : Bool) :
    ∑ r, (law (draws S m q h) (uniform n)).real
      (event R (branch J r) (D.derivedView f (fun x ↦ A (Derived.tags x)) k) (cut q b)) =
    M * ((law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b) - missed R J D f A S b) := by
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  let T := D.derivedView f B k
  let E := Position.stage T (Game.Accept k true) (cut q b)
  let O := outside R J D f A b
  let ν := law (draws S m q h) (uniform n)
  have all : ν.real (D.derivedEvent f B k b) = ν.real E := by
    cases b
    · exact congrArg ENNReal.toReal (D.derived_last f B k _ (fun _ ↦ limit _))
    · rw [D.derived_first]; rfl
  have sub : O ⊆ E := fun _ ho ↦ ho.1
  have me : MeasurableSet E := (Position.stage_past _ _ _).measurableSet
  have mo : MeasurableSet O := (outside_past R J D f A b).measurableSet
  let run := fun w : Coins (Draw P m q h) (Bits n) ↦ (T w.1).eval (ReadTree.cut (cut q b) w.2)
  have hit (w) : w ∈ E \ O ↔ Game.Accept k true (run w) ∧ (J (R w.1)).ok (run w) = true := by
    change (Game.Accept k true (run w) ∧ ¬ (Game.Accept k true (run w) ∧
      (J (R w.1)).ok (run w) = false)) ↔ _
    cases yes : (J (R w.1)).ok (run w) <;> simp
  rw [endpoint R J D f A S limit, all, ← measureReal_sdiff sub mo]
  refine Lottery.measure_sum ν (E \ O) _ (fun w ↦ (J (R w.1)).choose (run w)) (me.diff mo)
    (fun _ ↦ (past _ _ _ _).measurableSet) ?_ ?_
  · intro w hw
    exact (J (R w.1)).count _ ((hit w).mp hw).1 ((hit w).mp hw).2
  · intro w r
    exact (cell_iff (J (R w.1)) r (run w)).trans (and_congr_left' (hit w).symm)

end Score

variable {R J S A} {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {g : MapKey P n}
    (fill : P.SK) (pad : Bits n) (go : Matches g e f)
    (reads : Reads R J S A) (v : Two.Consistent S K)
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include reads limit room in
theorem Reads.ready (r : Fin L) : Ready R (branch J r) hh k A S K e f := by
  filter_upwards [reads] with x hx
  obtain ⟨_,good,_⟩ := hx
  intro y score
  let D := generate m q h hh K e
  let B := A (Derived.tags x)
  let T := Public.visible ((D.derived f).game.run B k (fun _ ↦ false) (x,y))
  have log := Timing.actual_derived D k (x,y) (fun _ ↦ false) B f
  obtain ⟨roster,free⟩ := good.enough r T log score
  have src := sources_of_roster ((J (R x)).mask r) hh K e f k x y _ B (limit _) room roster
  exact ⟨passed_of_sources _ hh K e f k x y _ B (limit _) room src,
    listed_of_wallet _ hh K e f k x y _ B (limit _) free⟩

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

include reads limit in
theorem Reads.last (r : Fin L) :
    diff (rate R (branch J r) hh g fill k A pad S (q+1)) = 0 := by
  apply Route.last _ _ _ _ _ _ _ _ _ limit
  filter_upwards [reads] with x hx
  obtain ⟨use,good,read⟩ := hx
  exact ⟨use,good.includes r,read⟩

variable [Countable X] (stable : Uniform R J)

include go reads v limit room stable in
theorem weighted :
    let D := generate m q h hh K e
    (M : ℝ) * (diff (fun b ↦ (law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b)) -
      gap R J S A hh K e f) =
      ∑ r : Fin L, diff (rate R (branch J r) hh g fill k A pad S 0) := by
  intro D
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  have eq (b : Bool) := weight R J S A D f limit b
  have bridge (b : Bool) :
      ∑ r : Fin L, rate R (branch J r) hh g fill k A pad S 0 b =
      M * ((law (draws S m q h) (uniform n)).real (D.derivedEvent f B k b) -
        missed R J D f A S b) := by
    rw [← eq b]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (start fill pad go v limit room (stable r) (reads.ready limit room r)
      (fun i ↦ guess (J i) r) b).symm
  rw [gap, diff, diff]
  simp only [diff, Finset.sum_sub_distrib, bridge, B, D]
  ring

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
