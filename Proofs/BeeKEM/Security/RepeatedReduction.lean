module

public import Proofs.BeeKEM.Security.RepeatedAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

abbrev Programs (P : Suite) (n q : Nat) := ∀ i : Slot q, Bool →
  Replay P (Side (Draw P q) n (i.val+1)) (Transcript Bool) n 2

def programs (e : P.SK ↪ Bits n) (fill : P.SK) (A : Game.Player Bool (Pair.Response P n))
    (k q : Nat) : Programs P n q :=
  fun i u ↦ replay e u i fill A k

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit) (B : Programs P n q)

noncomputable def hk : Odds q := fun i u ↦ (B i u).delivery.testH (width i)
  ((source S q).withPrefix n (i.val+1))

noncomputable def se : Odds q := fun i u ↦ (B i u).delivery.testE (width i)
  ((source S q).withPrefix n (i.val+1))

noncomputable def out : Odds q := fun i u ↦ (B i u).delivery.output (width i)
  ((source S q).withPrefix n (i.val+1))

noncomputable def cost : ℝ := expense (average (hk S B)) (average (se S B)) (average (out S B))

variable (K : Keys P) (e : P.SK ↪ Bits n) (A : Game.Player Bool (Pair.Response P n)) (k : Nat)

noncomputable def raw (q : Nat) : Odds q := fun i u b ↦
  (law (draws S q) (uniform n)).real ((generate q K e).authorEvent A k i.val u b)

def Realizes : Prop := ∀ (i : Slot q) (u : Bool),
    (∀ᵐ x ∂(source S q).inputs (width i), ∀ t,
      (generate q K e).authorSelect A k u (e (B i u).fill) (i.val, overlay K u i x, t) =
        (B i u).selected (attach x t)) ∧
    ∀ tr, (B i u).check (Public.visible tr) = true ↔ Game.Accept k true tr

variable {S B K e A k}

section
variable [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem realizes (v : Two.Consistent S K) (fill : P.SK)
    (scope : ∀ᵐ x ∂draws S q, Allowed K e k A x) :
    Realizes S (programs e fill A k q) K e A k := by
  intro i u
  refine ⟨?_, verdict_iff k⟩
  exact ((overlay_preserving S u i v).quasiMeasurePreserving.ae
    ((valid S q v).and scope)).mono fun _ h ↦ select_eq fill h.1 h.2

end

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem term (v : Two.Consistent S K) (rep : Realizes S B K e A k) (i : Slot q) (u : Bool) :
    diff (raw S K e A k q i u) =
      4 * (diff (hk S B i u) + diff (se S B i u)) + diff (out S B i u) := by
  have eq := (generate q K e).author_prob A k u (e (B i u).fill) (B i u) (overlay K u i)
    (overlay_preserving S u i v) (rep i u).1 (rep i u).2
  simp only [raw, diff, eq true, eq false]
  have h := (B i u).delivery.signed (width i) ((source S q).withPrefix n (i.val+1))
  norm_num only [Nat.cast_ofNat, Nat.reduceMul] at h
  exact h

theorem identity (v : Two.Consistent S K) (rep : Realizes S B K e A k)
    (queries : Game.QueryBound A (q+1)) :
    (generate q K e).controller.source.game.ki (law (draws S q) (uniform n)) A k =
      |2 * ((q+1 : Nat) : ℝ) * (4 * (diff (average (hk S B)) + diff (average (se S B))) +
        diff (average (out S B)))| := by
  rw [(generate q K e).ki_author_sum A k (draws S q) queries]
  exact congrArg abs (average_all _ _ _ _ (term v rep))

theorem reduce (v : Two.Consistent S K) (rep : Realizes S B K e A k)
    (queries : Game.QueryBound A (q+1)) :
    (generate q K e).controller.source.game.ki (law (draws S q) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) * cost S B := by
  rw [(generate q K e).ki_author_sum A k (draws S q) queries]
  exact average_bound _ _ _ _ (term v rep)

theorem bound (v : Two.Consistent S K) (fill : P.SK)
    {tail : Fork.Tail P n} (policy : Series.Policy tail)
    (queries : Game.QueryBound (Series.player tail) (q+1)) (e : P.SK ↪ Bits n) (k : Nat) :
    let A := Series.player tail
    (generate q K e).controller.source.game.ki (law (draws S q) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) * cost S (programs e fill A k q) :=
  reduce v (realizes v fill (ae_of_all _ fun x ↦ allowed K e k x policy queries)) queries

end Proofs.BeeKEM.Security.Live.Repeated
