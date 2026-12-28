module

public import Proofs.BeeKEM.Security.SelectLevelsOmitted
public import Proofs.BeeKEM.Security.SelectLevelsCertificate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat} {G : Groups m q L} {hh : 0 < h} {K : Keys P}
    {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n} {k : Nat}
    {A : Derived.Tagged P n m q} {i : Slot q}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {S : Sources P Unit}

theorem no_omission_of_admitted (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h)
    (ok : ∀ᵐ x ∂draws S m q h, ∀ y, let t := transcript hh K e f k A x y
      Screen.Accept k i.val t →
        (G.profile (G.part i t)).Admitted hh k t (HeaderLog.equalities (table x)))
    (b : Bool) : G.missedRate hh K e f k A i S b = 0 := by
  let X := {x : Draw P m q h | ¬ ∀ y, let t := transcript hh K e f k A x y
    Screen.Accept k i.val t →
      (G.profile (G.part i t)).Admitted hh k t (HeaderLog.equalities (table x))}
  have null : draws S m q h X = 0 := ae_iff.mp ok
  have sub : G.missed hh K e f k A i b ⊆ X ×ˢ Set.univ := by
    rintro ⟨x,y⟩ miss
    refine ⟨fun good ↦ ?_, Set.mem_univ _⟩
    obtain ⟨v,eq,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) f k
      (A (Derived.tags x)) x (ReadTree.cut (FlexEnd.At.cut i b) y)
    have view : outcome hh K e f k A i b (x,y) = transcript hh K e f k A x v := eq
    rw [G.missed_iff hh K e f k A i limit room, view] at miss
    exact miss.2 (good v miss.1)
  have zero : law (draws S m q h) (uniform n) (G.missed hh K e f k A i b) = 0 :=
    measure_mono_null sub (by rw [law, Measure.prod_prod, null, zero_mul])
  rw [missedRate, measureReal_def, zero, ENNReal.toReal_zero]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups
