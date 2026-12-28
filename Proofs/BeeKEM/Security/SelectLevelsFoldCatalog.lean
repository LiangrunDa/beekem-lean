module

public import Proofs.BeeKEM.Security.SelectLevelsFoldIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

variable {L : Nat}

structure Listing (m q L : Nat) where
  policy : Fin L → Policy m q
  test : Fin L → Transcript (User m) → Bool

namespace Listing

variable (G : Listing m q L) (hh : 0 < h) (k : Nat) (i : Slot q)

def Positive := ∀ r t, G.test r t = true → t.guess = true

def Unique := ∀ t r s, G.test r t = true → G.test s t = true → r = s

def event (x : Draw P m q h) (t : Transcript (User m)) :=
  ∃ r, retained (G.policy r) (G.test r) hh k i x t

theorem on_event {x : Draw P m q h} (hit : G.event hh k i x t) :
    ∃ r, G.test r t = true := by
  obtain ⟨r,yes⟩ := hit
  exact ⟨r,yes.1.1⟩

variable (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (fill : P.SK) (pad : Bits n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def value (b : Bool) :=
  ∑ r, Groups.originalRate hh K e f k A S (retained (G.policy r) (G.test r) hh k i) b

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem value_eq (unique : G.Unique) :
    G.value hh k i K e f A S = Groups.originalRate hh K e f k A S (G.event hh k i) := by
  funext b
  exact (Fold.union hh K e f k A S (fun r ↦ retained (G.policy r) (G.test r) hh k i)
    (fun _ t r s l u ↦ unique t r s l.1.1 u.1.1) b).symm

variable (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : G.Positive)
    (d : Phase.Private.Single.Target.Choice m q)

open Phase.Private.Single

include v independent room pos

theorem flex_terms (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (before : ∀ tags, Target.Before d (A tags)) :
    let i := d.2.2.1
    diff (G.value hh k i K e (Derived.transform enc decode) A S) =
      ∑ r, ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        flexGap (G.policy r) l.val (G.test r) hh fill k pad i (Fin.castLE i.isLt a) b A enc S) := by
  intro i
  rw [diff,value,value,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact flex_exact _ _ hh K e k A fill pad S v independent room (pos r) d enc decode
    parse uniformKey limit before

theorem raw_terms (B : Player P n m) (limit : Game.QueryBound B (q+1))
    (before : Target.Before d B) :
    let i := d.2.2.1
    diff (G.value hh k i K e Data.unchanged (fun _ ↦ B) S) =
      ∑ r, ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        rawGap (G.policy r) l.val (G.test r) hh fill k pad i (Fin.castLE i.isLt a) b e B S) := by
  intro i
  rw [diff,value,value,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact raw_exact _ _ hh K e k fill pad S v independent room (pos r) d B limit before

end Listing

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
