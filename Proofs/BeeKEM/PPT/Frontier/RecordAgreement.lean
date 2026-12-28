module

public import Proofs.BeeKEM.Security.SelectLevelsOmitted
public import Proofs.BeeKEM.Security.SelectLevelsCertificate
public import Proofs.BeeKEM.Security.SelectLevelsGraph
public import Proofs.BeeKEM.Security.SelectLevelsRegistrationWidth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (G : Groups m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit) (p : Transcript (User m) → Prop)

noncomputable def publicMiss (b : Bool) : ℝ :=
  (law (draws S m q h) (uniform n)).real {w |
    let t := outcome hh K e f k A i b w
    Screen.Accept k i.val t ∧ ¬ p t}

local notation "ν" => law (draws S m q h) (uniform n)
local notation "ε" => repeats S m q h

private theorem compare_public {X Y : Set (Trial P n m q h)}
    (sub : ∀ w, Function.Injective (table w.1) → w ∈ X → w ∈ Y) :
    (ν).real X ≤ (ν).real Y + (ε).toReal := by
  have finite : ε ≠ ⊤ := measure_ne_top _ _
  have bound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,finite⟩)
    (agree_rate S sub)
  rw [ENNReal.toReal_add (measure_ne_top _ _) finite] at bound
  exact bound

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] in
private theorem same_outcome_zero (zero : n = 0) (w : Trial P n m q h) :
    outcome hh K e f k A i true w = outcome hh K e f k A i false w := by
  have : Subsingleton (Bits n) := by
    subst n
    exact ⟨fun x y ↦ funext fun j ↦ Fin.elim0 j⟩
  unfold outcome
  rw [Subsingleton.elim (ReadTree.cut (FlexEnd.At.cut i true) w.2)
    (ReadTree.cut (FlexEnd.At.cut i false) w.2)]

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : ∀ (x : Draw P m q h) y, Function.Injective (table x) →
      let t := transcript hh K e f k A x y
      Screen.Accept k i.val t → ((Evidence.byLog q h k t).Valid (G.profile (G.part i t)) ↔ p t))

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] in
include limit room ok in
theorem publicMiss_agree (b : Bool) (w : Trial P n m q h) (inj : Function.Injective (table w.1)) :
    w ∈ G.missed hh K e f k A i b ↔
      let t := outcome hh K e f k A i b w
      Screen.Accept k i.val t ∧ ¬ p t := by
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) f k
    (A (Derived.tags w.1)) w.1 (ReadTree.cut (FlexEnd.At.cut i b) w.2)
  have view : outcome hh K e f k A i b w = transcript hh K e f k A w.1 y := eq
  rw [G.missed_iff hh K e f k A i limit room, view]
  let t := transcript hh K e f k A w.1 y
  let M := G.profile (G.part i t)
  have same (hit : Screen.Accept k i.val t) :
      M.Admitted hh k t (HeaderLog.equalities (table w.1)) ↔ p t := by
    apply Iff.trans _ (ok w.1 y inj hit)
    rw [Evidence.byLog_eq inj]
    exact Profile.admitted_iff_valid hh M k K e f w.1 y (fun _ ↦ false)
      (A (Derived.tags w.1)) (limit _) room (.of_injective inj)
  exact ⟨fun miss ↦ ⟨miss.1, mt (same miss.1).mpr miss.2⟩,
    fun miss ↦ ⟨miss.1, mt (same miss.1).mp miss.2⟩⟩

include limit room ok in
theorem publicMiss_bound :
    ENNReal.ofReal |diff (G.missedRate hh K e f k A i S) - diff (publicMiss hh K e f k A i S p)| ≤
      Registration.active n (repeats S m q h) + Registration.active n (repeats S m q h) := by
  let X := G.missed hh K e f k A i
  let Y (b : Bool) := {w : Trial P n m q h |
    let t := outcome hh K e f k A i b w
    Screen.Accept k i.val t ∧ ¬ p t}
  change ENNReal.ofReal |((ν).real (X true) - (ν).real (X false)) -
    ((ν).real (Y true) - (ν).real (Y false))| ≤ _
  by_cases zero : n = 0
  · have same := same_outcome_zero hh K e f k A i zero
    have xeq : X true = X false := by
      ext w
      rw [G.missed_iff hh K e f k A i limit room, G.missed_iff hh K e f k A i limit room,
        same w]
    have yeq : Y true = Y false := by
      ext w
      simp only [Y, Set.mem_ofPred_eq, same w]
    simp [xeq, yeq]
  have agree (b : Bool) (w : Trial P n m q h) (inj : Function.Injective (table w.1)) :
      w ∈ X b ↔ w ∈ Y b := G.publicMiss_agree hh K e f k A i p limit room ok b w inj
  have upper (b : Bool) : (ν).real (X b) ≤ (ν).real (Y b) + (ε).toReal :=
    compare_public S (fun w inj ↦ (agree b w inj).mp)
  have lower (b : Bool) : (ν).real (Y b) ≤ (ν).real (X b) + (ε).toReal :=
    compare_public S (fun w inj ↦ (agree b w inj).mpr)
  have bound : |((ν).real (X true) - (ν).real (X false)) -
      ((ν).real (Y true) - (ν).real (Y false))| ≤ (ε).toReal + (ε).toReal := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith only [upper true, lower false], by linarith only [upper false, lower true]⟩
  simp only [Registration.active, ite_eq_right zero]
  exact (ENNReal.ofReal_le_ofReal bound).trans (ENNReal.ofReal_add_le.trans
    (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups
