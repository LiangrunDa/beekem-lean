module

public import Proofs.BeeKEM.PPT.Frontier.MovingAxisBase
public import Proofs.BeeKEM.PPT.Frontier.RepeatFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Listing

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}
    (G : Listing m q L) (hh : 0 < h) (k : Nat) (i : Slot q)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

local notation "ν" => law (draws S m q h) (uniform n)
local notation "ε" => Groups.repeats S m q h
local notation "tr" => Groups.outcome hh K e f k A i
local notation "rate" => axisRate hh K e f k A i S
local notation "slice" => Screen.slice (generate m q h hh K e) f
  (fun x ↦ A (Derived.tags x)) k (draws S m q h) i.val

private theorem compare {X Y : Set (Groups.Trial P n m q h)}
    (sub : ∀ w, Function.Injective (Wide.table w.1) → w ∈ X → w ∈ Y) :
    (ν).real X ≤ (ν).real Y + (ε).toReal := by
  have finite : ε ≠ ⊤ := measure_ne_top _ _
  have bound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,finite⟩)
    (Groups.agree_rate S sub)
  rw [ENNReal.toReal_add (measure_ne_top _ _) finite] at bound
  exact bound

private theorem rate_zero (zero : n = 0) (p : Draw P m q h → Transcript (User m) → Prop) :
    diff (rate p) = 0 := by
  have : Subsingleton (Bits n) := by
    subst n
    exact ⟨fun x y ↦ funext fun j ↦ Fin.elim0 j⟩
  have eq (w : Groups.Trial P n m q h) : tr true w = tr false w := by
    unfold Groups.outcome
    rw [Subsingleton.elim (ReadTree.cut (FlexEnd.At.cut i true) w.2)
      (ReadTree.cut (FlexEnd.At.cut i false) w.2)]
  simp only [diff,axisRate,eq,sub_self]

theorem rate_error (p r : Draw P m q h → Transcript (User m) → Prop)
    (agree : ∀ b w, Function.Injective (Wide.table w.1) → (p w.1 (tr b w) ↔ r w.1 (tr b w))) :
    ENNReal.ofReal |diff (rate p) - diff (rate r)| ≤
      Registration.active n ε + Registration.active n ε := by
  by_cases zero : n = 0
  · rw [rate_zero hh k i K e f A S zero,rate_zero hh k i K e f A S zero]
    simp
  have upper (b : Bool) : rate p b ≤ rate r b + (ε).toReal :=
    compare S (fun w inj ↦ (agree b w inj).mp)
  have lower (b : Bool) : rate r b ≤ rate p b + (ε).toReal :=
    compare S (fun w inj ↦ (agree b w inj).mpr)
  have bound : |diff (rate p) - diff (rate r)| ≤ (ε).toReal + (ε).toReal := by
    rw [diff,diff,abs_sub_le_iff]
    exact ⟨by linarith only [upper true,lower false],by linarith only [upper false,lower true]⟩
  simp only [Registration.active,ite_eq_right zero]
  exact (ENNReal.ofReal_le_ofReal bound).trans (ENNReal.ofReal_add_le.trans
    (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

private theorem subtract_missed (p : Transcript (User m) → Prop) (b : Bool) :
    slice b - Groups.publicMiss hh K e f k A i S p b =
      rate (fun _ t ↦ Screen.Accept k i.val t ∧ p t) b := by
  let X := {w : Groups.Trial P n m q h | Screen.Accept k i.val (tr b w)}
  let Y := {w : Groups.Trial P n m q h | Screen.Accept k i.val (tr b w) ∧ ¬p (tr b w)}
  have sub : Y ⊆ X := fun _ w ↦ w.1
  have meas : MeasurableSet Y := by
    apply Past.measurableSet (j := FlexEnd.At.cut i b)
    intro x y same
    simp only [Y,Set.mem_ofPred_eq,Groups.outcome,same.1,ReadTree.cut_prefix same.2]
  change (ν).real X - (ν).real Y = _
  rw [← measureReal_sdiff sub meas]
  apply congrArg (Measure.real _)
  ext w
  simp only [X,Y,Set.mem_sdiff,Set.mem_ofPred_eq]
  tauto

theorem axis_error (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (ok : G.Sound k i) (unique : G.Unique)
    (p : Transcript (User m) → Prop)
    (eq : ∀ t, Replay.RealLog q hh k t → Screen.Accept k i.val t → (p t ↔ G.covered hh k i t)) :
    ENNReal.ofReal |(diff slice - diff (Groups.publicMiss hh K e f k A i S p)) -
      diff (G.axis hh k i K e f A S)| ≤ Registration.active n ε + Registration.active n ε := by
  have sub : diff slice - diff (Groups.publicMiss hh K e f k A i S p) =
      diff (rate (fun _ t ↦ Screen.Accept k i.val t ∧ p t)) := by
    rw [diff,diff,diff,sub_sub_sub_comm,subtract_missed hh k i K e f A S p true,
      subtract_missed hh k i K e f A S p false]
  rw [sub,G.axis_eq hh k i K e f A S unique]
  apply rate_error
  intro b w inj
  obtain ⟨y,view,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) f k
    (A (Derived.tags w.1)) w.1 (ReadTree.cut (FlexEnd.At.cut i b) w.2)
  have same : tr b w = Groups.transcript hh K e f k A w.1 y := view
  rw [same]
  have real : Replay.RealLog q hh k (Groups.transcript hh K e f k A w.1 y) :=
    .mk K e f w.1 y (fun _ ↦ false) (A (Derived.tags w.1)) (limit _) room inj
  refine Iff.trans ?_ (G.event_iff hh k i K e f w.1 inj y (fun _ ↦ false)
    (A (Derived.tags w.1)) (limit _) room ok).symm
  constructor
  · exact fun hit ↦ (eq _ real hit.1).mp hit.2
  · intro covered
    obtain ⟨r,test,_⟩ := id covered
    have hit := ok r _ test
    exact ⟨hit,(eq _ real hit).mpr covered⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Listing
