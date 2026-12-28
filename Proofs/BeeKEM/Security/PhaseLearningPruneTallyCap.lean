module

public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyIff
public import Proofs.BeeKEM.Security.OracleRandomBitsCapLearn
public import Proofs.BeeKEM.Security.PhaseLearningPruneCapProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}
open Oracle.RandomBits (SameTraining)
open Phase.Auto (Cuts)

def check (k : Nat) (D : Policy P m q h B) (x : Draw P m q h) (v : Trace m) : Bool :=
  verdict k v && !(D.design (table x) k).ok v

theorem check_cap (k : Nat) (D : Policy P m q h B) (x : Draw P m q h)
    {v : Trace m} (len : v.log.length ≤ q+1) :
    check k D x v = check (cap (q+1) k) D x v := by
  have eq : (D.design (table x) k).ok v = (D.design (table x) (cap (q+1) k)).ok v := by
    apply Bool.eq_iff_iff.mpr
    rw [Policy.ok, Policy.ok]
    exact exists_congr fun _ ↦ Cap.valid_iff k _ _ len
  rw [check, check, Cap.verdict_eq k len,eq]

theorem as_check (k : Nat) (C : Plan m q B W) (Y : Fin w → Joint.Pair m)
    (pos : 0 < w) (t i : Nat) (b : Bool) (j : Fin w) (x : Draw P m q h) :
    vote k C Y pos t i b j = check k (Prune.train k C Y pos t i) x (Y j b) := by
  apply Bool.eq_iff_iff.mpr
  rw [vote,check,mark_iff,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Policy.ok]
  have eq : verdict k (Y j b) = true ↔ Game.Accept k true (Y j b) := by
    simp only [Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff]
  rw [eq]
  rfl

section Programs

variable {P : Nat → Suite} {bits m q N W h B w : Nat → Nat}
    (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    {A : Derived.Actors P bits m q} {C : Plans bits m q N B W}
    (X : Drawers P m q h w) (pw : ∀ z, 0 < w z) (t : Nat → Nat)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) (stable : SameTraining C J P h)

include lim stable

theorem poll_cap (z k : Nat) :
    poll J hh K e f A C X pw t z k = poll J hh K e f A C X pw t z (cap (q z+1) k) := by
  let Y := Joint.records J hh K e f A X
  let U := Prune.fit P h C Y (width_pos bits q pw) t
  let x := X z ⟨0,pw z⟩
  funext b a
  have eq : U a.1.val z k = U a.1.val z (cap (q z+1) k) :=
    stable hh K e f A X lim pw t a.1.val z k
  unfold poll ballot
  rw [as_check (x := x),as_check (x := x)]
  change check k (U a.1.val z k a.2.1) x (Y z k a.2.1 a.2.2 b) =
    check _ (U a.1.val z (cap (q z+1) k) a.2.1) x (Y z (cap (q z+1) k) a.2.1 a.2.2 b)
  have recEq : Y z k = Y z (cap (q z+1) k) := Cap.records_eq J hh K e f X lim z k
  rw [check_cap k _ _ (Cap.records_length J hh K e f X lim z k a.2.1 a.2.2 b),eq,← recEq]

end Programs

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally
