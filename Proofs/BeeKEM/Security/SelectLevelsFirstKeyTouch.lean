module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
  (ω : Coins Ω (Bits n)) (w : Nat → Bool)

variable (A : Veil.Player U P n) (b : Nat)

theorem change_iff (x : P.PK) :
    lookup fill D f k ω w (b+1) A x ≠ lookup fill D f k ω w b A x ↔
      (trace D f k ω w A).eraseDups[b]? = some x ∧ (D.keys ω.1).sk x ≠ fill := by
  rw [← new_iff]
  by_cases small : x ∈ known b (trace D f k ω w A)
  · have big := known_mono b (trace D f k ω w A) small
    simp [lookup,table,small,big]
  by_cases big : x ∈ known (b+1) (trace D f k ω w A) <;> simp [lookup,table,small,big]

theorem patch (x : P.PK) (atx : (trace D f k ω w A).eraseDups[b]? = some x) :
    lookup fill D f k ω w b A x = fill ∧
    lookup fill D f k ω w (b+1) A =
      Function.update (lookup fill D f k ω w b A) x ((D.keys ω.1).sk x) := by
  have mem := (new_iff b _).mpr atx
  refine ⟨by simp [lookup,table,mem.2],?_⟩
  funext p
  by_cases same : p = x
  · subst p
    simp [lookup,table,mem.1]
  rw [Function.update_of_ne same]
  by_contra ne
  exact same (Option.some.inj (((change_iff fill D f k ω w A b p).mp ne).1.symm.trans atx))

theorem pivotal
    (changed : (D.derived f).game.run (player fill k (b+1) A) k w ω ≠
      (D.derived f).game.run (player fill k b A) k w ω) :
    ∃ x, (trace D f k ω w A).eraseDups[b]? = some x ∧ (D.keys ω.1).sk x ≠ fill := by
  by_contra no
  have eq : lookup fill D f k ω w (b+1) A = lookup fill D f k ω w b A := by
    funext x
    by_contra diff
    exact no ⟨x,(change_iff fill D f k ω w A b x).mp diff⟩
  apply changed
  rw [(offline fill D f k ω w (b+1) A).1,(offline fill D f k ω w b A).1,eq]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
