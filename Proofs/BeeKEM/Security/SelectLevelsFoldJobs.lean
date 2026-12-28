module

public import Proofs.BeeKEM.Security.SelectLevelsFoldError
public import Proofs.BeeKEM.Security.SelectLevelsCompile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

structure Jobs (m q L : Nat) extends Listing m q L where
  depth : Fin L → Nat

variable {L : Nat}

def Jobs.profile (J : Jobs m q L) (r : Fin L) : Profile m q :=
  ⟨fun _ ↦ false,fun _ ↦ J.depth r⟩

namespace Listing

variable (G : Listing m q L)

def expand (h : Nat) : Jobs m q (L*(h+1)) where
  mask r := G.mask (finProdFinEquiv.symm r : Fin L × Fin (h+1)).1
  test r := G.test (finProdFinEquiv.symm r : Fin L × Fin (h+1)).1
  depth r := (finProdFinEquiv.symm r : Fin L × Fin (h+1)).2.val

theorem sum_expand (h R : Nat)
    (f : Mask m q → Nat → (Transcript (User m) → Bool) → Fin R → ℝ) :
    (∑ r, ∑ a, ∑ d : Fin (h+1), f (G.mask r) d.val (G.test r) a) =
      ∑ x, ∑ a, f ((G.expand h).mask x) ((G.expand h).depth x) ((G.expand h).test x) a := by
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [expand,Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end Listing

namespace Jobs

variable (J : Jobs m q L) (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n) (i : Slot q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def flexSum (A : Derived.Tagged P n m q) (enc : P.DK → Bits n) :=
  ∑ r, ∑ a : Fin (i.val+1), diff (fun b ↦
    flexGap (J.mask r) (J.depth r) (J.test r) hh fill k pad i (Fin.castLE i.isLt a) b A enc S)

noncomputable def rawSum (B : Player P n m) (e : P.SK ↪ Bits n) :=
  ∑ r, ∑ a : Fin (i.val+1), diff (fun b ↦
    rawGap (J.mask r) (J.depth r) (J.test r) hh fill k pad i (Fin.castLE i.isLt a) b e B S)

end Jobs

namespace Listing

open Phase.Private.Single

variable (G : Listing m q L) (hh : 0 < h) (k : Nat) (K : Keys P) (e : P.SK ↪ Bits n)
    (fill : P.SK) (pad : Bits n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : G.Positive) (d : Target.Choice m q)

include v independent room pos

theorem flex_expand (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    (decode : Bits n → P.SK) (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (before : ∀ tags, Target.Before d (A tags)) :
    diff (G.value hh k d.2.2.1 K e (Derived.transform enc decode) A S) =
      (G.expand h).flexSum hh fill k pad d.2.2.1 S A enc := by
  rw [G.flex_terms hh k K e A fill pad S v independent room pos d enc decode parse
    uniformKey limit before]
  exact G.sum_expand h (d.2.2.1.val+1) (fun M cut test a ↦ diff fun b ↦
    flexGap M cut test hh fill k pad d.2.2.1 (Fin.castLE d.2.2.1.isLt a) b A enc S)

theorem raw_expand (B : Player P n m) (limit : Game.QueryBound B (q+1))
    (before : Target.Before d B) :
    diff (G.value hh k d.2.2.1 K e Data.unchanged (fun _ ↦ B) S) =
      (G.expand h).rawSum hh fill k pad d.2.2.1 S B e := by
  rw [G.raw_terms hh k K e fill pad S v independent room pos d B limit before]
  exact G.sum_expand h (d.2.2.1.val+1) (fun M cut test a ↦ diff fun b ↦
    rawGap M cut test hh fill k pad d.2.2.1 (Fin.castLE d.2.2.1.isLt a) b e B S)

end Listing

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
