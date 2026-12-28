module

public import Proofs.BeeKEM.Security.GuardReplay
public import Proofs.BeeKEM.Security.LiveGuardChoiceLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit) (B : Programs P n q)

noncomputable def hk : Odds q := fun i u r ↦ (B i u r).delivery.testH (width i)
  ((source S q).withPrefix n (i.val+1))

noncomputable def se : Odds q := fun i u r ↦ (B i u r).delivery.testE (width i)
  ((source S q).withPrefix n (i.val+1))

noncomputable def out : Odds q := fun i u r ↦ (B i u r).delivery.output (width i)
  ((source S q).withPrefix n (i.val+1))

noncomputable def cost : ℝ := expense (average (hk S B)) (average (se S B)) (average (out S B))

variable (K : Keys P) (e : P.SK ↪ Bits n) (A : Game.Player Bool (Pair.Response P n)) (k : Nat)

noncomputable def raw (q : Nat) : Odds q := fun i u r b ↦
  (law (draws S q) (uniform n)).real (partEvent K e A k u i r b)

def Realizes : Prop := ∀ (i : Slot q) (u : Bool) (r : Earlier i),
  ∀ᵐ x ∂(source S q).inputs (width i), ∀ t z b,
    ((world K u r x, t), z) ∈ partSingle K e A k u i r b ↔
      (attach x t, z) ∈ (B i u r).event (width i) b

variable {S B K e A k} {tail : Fork.Tail P n}

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem term (v : Two.Consistent S K) (rep : Realizes S B K e A k)
    (i : Slot q) (u : Bool) (r : Earlier i) :
    diff (raw S K e A k q i u r) =
      4 * (diff (hk S B i u r) + diff (se S B i u r)) + diff (out S B i u r) := by
  have eq := part_prob_both K e A k u i r (B i u r) (world K u r)
    (world_preserving S u r v) (rep i u r)
  simp only [raw, diff, eq true, eq false]
  have h := (B i u r).delivery.signed (width i) ((source S q).withPrefix n (i.val+1))
  norm_num only [Nat.cast_ofNat, Nat.reduceMul] at h
  exact h

theorem identity (v : Two.Consistent S K) (rep : Realizes S B K e (Series.player tail) k)
    (ok : Series.PolicyOpen tail) (queries : Game.QueryBound (Series.player tail) (q+1)) :
    (generate q K e).controller.source.game.ki (law (draws S q) (uniform n))
        (Series.player tail) k =
      |factor q * (4 * (diff (average (hk S B)) + diff (average (se S B))) +
        diff (average (out S B)))| := by
  rw [ki_parts K e k (draws S q) ok queries]
  exact congrArg abs (average_all (raw S K e (Series.player tail) k q) (hk S B)
    (se S B) (out S B) (term v rep))

theorem reduce (v : Two.Consistent S K) (rep : Realizes S B K e (Series.player tail) k)
    (ok : Series.PolicyOpen tail) (queries : Game.QueryBound (Series.player tail) (q+1)) :
    (generate q K e).controller.source.game.ki (law (draws S q) (uniform n))
        (Series.player tail) k ≤ factor q * cost S B := by
  rw [ki_parts K e k (draws S q) ok queries]
  exact average_bound (raw S K e (Series.player tail) k q) (hk S B)
    (se S B) (out S B) (term v rep)

end Proofs.BeeKEM.Security.Live.Repeated.Guard
