module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrigin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

open Phase.Private.Single

variable (F : Mask m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable (fill : P.SK) (pad : Bits n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : ∀ t, test t = true → t.guess = true)
    (d : Target.Choice m q)

include v independent room pos

theorem flex_exact (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (before : ∀ tags, Target.Before d (A tags)) :
    let i := d.2.2.1
    diff (Groups.originalRate hh K e (Derived.transform enc decode) k A S (retained F test hh k i)) =
      ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        flexGap F l.val test hh fill k pad i (Fin.castLE i.isLt a) b A enc S) := by
  intro i
  exact (origin F test hh K e _ k A i S limit room ⟨d,rfl,before⟩ pos (derived enc)
    fill pad (derived_matches enc parse) v).trans
      (flex_terms F test hh fill k pad i A enc S v independent uniformKey limit)

theorem raw_exact (B : Player P n m) (limit : Game.QueryBound B (q+1))
    (before : Target.Before d B) :
    let i := d.2.2.1
    diff (Groups.originalRate hh K e Data.unchanged k (fun _ ↦ B) S (retained F test hh k i)) =
      ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        rawGap F l.val test hh fill k pad i (Fin.castLE i.isLt a) b e B S) := by
  intro i
  exact (origin F test hh K e _ k (fun _ ↦ B) i S (fun _ ↦ limit) room ⟨d,rfl,fun _ ↦ before⟩
    pos (plain e) fill pad (plain_matches e) v).trans
      (raw_terms F test hh fill k pad i e B S v independent limit)

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
