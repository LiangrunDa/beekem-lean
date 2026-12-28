module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCompile
public import Proofs.BeeKEM.Security.SelectLevelsViews

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

open Cost (Tick)
open Select.Meter.Actor (Tagged fixed_fits)
open Select.Common.Compile (Checker)
open AllowedTargets (combine)
variable {L p u : Nat} {σ : Type}

abbrev Checks (G : Listing m q L) := ∀ r, Checker (G.test r)

def Checks.Within {G : Listing m q L} (c : Checks G) (p : Nat) :=
  ∀ r, (c r).Within q p

def Checks.expand {G : Listing m q L} (c : Checks G) (h : Nat) :
    Checks (G.expand h).toListing :=
  fun r ↦ c (finProdFinEquiv.symm r : Fin L × Fin (h+1)).1

theorem Checks.expand_within {G : Listing m q L} {c : Checks G} (ok : c.Within p) (h : Nat) :
    (c.expand h).Within p := fun _ ↦ ok _

def viewCost (m q h p u : Nat) := Charge.fee m q h p u + (h*7+2) + 8

theorem view_poly {m q h p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ viewCost (m z) (q z) (h z) (p z) (u z)) :=
  ((Charge.poly pm pq ph pp pu).add
    ((ph.mul (PolyBound.const 7)).add (PolyBound.const 2))).add (PolyBound.const 8)

variable (G : Jobs m q L) (c : Checks G.toListing)
    (hh : 0 < h) (enc : P.DK → Bits n) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Tagged P m n q σ) (B : Select.Meter.Actor.Code P m n σ)
    (pad : Bits n) (i : Slot q)

def places : Fin (L*(i.val+1)) → Levels.Meter.Place m q :=
  combine (fun r a ↦ (G.profile r, Fin.castLE i.isLt a))

def flexViews : Flex.Machine.Code (combine
    (G.flexAt hh enc fill k (Select.Meter.Actor.select A) pad i)) :=
  fun idx b ↦
    let v : Fin L × Fin (i.val+1) := finProdFinEquiv.symm idx
    { run := fun ps w pk vs out ↦
        let cache := Cost.Path.table fun l ↦ (⟨enc (out l),4⟩ : Tick _)
        let run := Charge.compute (G.mask v.1) (G.depth v.1) (c v.1) hh (derived enc) fill k A pad
          i (Fin.castLE i.isLt v.2) b ps w pk vs cache.value
        ⟨run.value,run.steps + cache.steps + 8⟩
      correct := by
        intro ps w pk vs out
        simp only [Cost.Path.table_value,Charge.compute_value]
        rfl }

def rawViews : Raw.Machine.Code (combine (G.rawAt hh e fill k (B.player (q+1)) pad i)) :=
  fun idx b ↦
    let v : Fin L × Fin (i.val+1) := finProdFinEquiv.symm idx
    let j := Fin.castLE i.isLt v.2
    { run := fun ps w vs out ↦
        Charge.compute (G.mask v.1) (G.depth v.1) (c v.1) hh (plain e) fill k
          (Select.Meter.Actor.fixed q B) pad i j b ps w (Derived.tags w.1.1.1 j) vs out
      correct := by
        intro ps w vs out
        rw [Charge.compute_value]
        rfl }

theorem flex_limited (fee : c.Within p) (price : Select.Meter.Actor.Fits A u) :
    Flex.Machine.Limited (flexViews G c hh enc fill k A pad i) (viewCost m q h p u) := by
  intro idx b ps w pk vs out
  apply Nat.add_le_add_right _ 8
  refine Nat.add_le_add (Charge.compute_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fee _) price) ?_
  exact Cost.Path.table_steps (p := 4) fun _ ↦ le_rfl

theorem raw_limited (fee : c.Within p) (price : B.Within (q+1) u) :
    Raw.Machine.Limited (rawViews G c hh e fill k B pad i) (viewCost m q h p u) := by
  intro idx b ps w vs out
  apply le_trans _ (Nat.le_add_right _ 8)
  apply le_trans _ (Nat.le_add_right _ (h*7+2))
  exact Charge.compute_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fee _) (fixed_fits price)

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
