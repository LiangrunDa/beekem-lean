module

public import Scratch.BeeKEMPPT.LendAxis

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Levels Levels.Online
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}
    (F : Mask m q) (fill : P.SK) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Family P n m q) (i : Wide.Slot q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

local notation "ν" => law (draws S m q h) (uniform n)
local notation "ε" => Groups.repeats S m q h
local notation "rate" => axisRate F fill hh K e f k A i S
private theorem compare {X Y : Set (Groups.Trial P n m q h)}
    (sub : ∀ w, Function.Injective (Wide.table w.1) → w ∈ X → w ∈ Y) :
    (ν).real X ≤ (ν).real Y + (ε).toReal := by
  have finite : ε ≠ ⊤ := measure_ne_top _ _
  have bound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,finite⟩)
    (Groups.agree_rate S sub)
  rwa [ENNReal.toReal_add (measure_ne_top _ _) finite] at bound

private theorem rate_zero (zero : n = 0) (p : Draw P m q h → Transcript (User m) → Prop) :
    diff (rate p) = 0 := by
  have : Subsingleton (Bits n) := by
    subst n
    exact ⟨fun x y ↦ funext fun j ↦ Fin.elim0 j⟩
  have eq (w : Groups.Trial P n m q h) :
      Groups.outcome hh K e f k (A (funds F hh fill w.1)) i true w =
      Groups.outcome hh K e f k (A (funds F hh fill w.1)) i false w := by
    unfold Groups.outcome
    rw [Subsingleton.elim (ReadTree.cut (FlexEnd.At.cut i true) w.2)
      (ReadTree.cut (FlexEnd.At.cut i false) w.2)]
  simp only [diff,axisRate,eq,sub_self]

theorem rate_error (p r : Draw P m q h → Transcript (User m) → Prop)
    (agree : ∀ b (w : Groups.Trial P n m q h), Function.Injective (Wide.table w.1) →
      (p w.1 (Groups.outcome hh K e f k (A (funds F hh fill w.1)) i b w) ↔
        r w.1 (Groups.outcome hh K e f k (A (funds F hh fill w.1)) i b w))) :
    ENNReal.ofReal |diff (rate p) - diff (rate r)| ≤
      Registration.active n ε + Registration.active n ε := by
  by_cases zero : n = 0
  · rw [rate_zero F fill hh K e f k A i S zero,rate_zero F fill hh K e f k A i S zero]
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

theorem axis_error (C : Adaptive.Policy m q) (test : Transcript (User m) → Bool)
    (limit : ∀ u tags, Game.QueryBound (A u tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (ok : ∀ t, test t = true → Screen.Accept k i.val t) :
    ENNReal.ofReal |diff (rate (fun _ t ↦ test t = true ∧ Covers (C.atLog t) hh k i t)) -
      diff (rate (Adaptive.retained C test hh k i))| ≤
      Registration.active n ε + Registration.active n ε := by
  apply rate_error
  intro b w inj
  let G : Adaptive.Listing m q 1 := ⟨fun _ ↦ C,fun _ ↦ test⟩
  let u := funds F hh fill w.1
  let B := A u (Derived.tags w.1)
  obtain ⟨y,view,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) f k
    B w.1 (ReadTree.cut (FlexEnd.At.cut i b) w.2)
  have same : Groups.outcome hh K e f k (A u) i b w =
      Groups.transcript hh K e f k (A u) w.1 y := view
  rw [same]
  have cover := G.event_iff hh k i K e f w.1 inj y (fun _ ↦ false) B
    (limit u _) room (fun _ ↦ ok)
  exact ⟨fun yes ↦ (cover.mpr ⟨0,yes⟩).choose_spec,fun yes ↦ (cover.mp ⟨0,yes⟩).choose_spec⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
