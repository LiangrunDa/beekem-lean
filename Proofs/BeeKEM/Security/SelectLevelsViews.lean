module

public import Proofs.BeeKEM.Security.SelectLevelsThrough
public import Proofs.BeeKEM.Security.SelectLevelsCompile
public import Proofs.BeeKEM.Security.FlexEfficient
public import Proofs.BeeKEM.Security.RawEfficient

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Select.Meter (Classifier)
open Select.Meter.Actor (Code Tagged fixed fixed_fits select)
open Select.Common.Compile (Checker)
open AllowedTargets (combine)
open Flex.Machine (target answer)
open Wave.Machine (receive)

variable {L p u : Nat} {σ : Type}

variable {part : Partition m q L}

def verdictAt (c : Classifier part) (k : Nat) (i : Slot q) (r : Fin L) :
    Checker (judge part k i r) :=
  ⟨Select.Meter.evaluate k c i r,Select.Meter.evaluate_value k c i r⟩

def terminal (q p : Nat) := Later.Meter.markBound q + (p+1) + 1

theorem verdict_bound {c : Classifier part} (limit : c.Within p) (k : Nat) (i : Slot q) (r : Fin L) :
    (verdictAt c k i r).Within q (terminal q p) :=
  fun t len views ↦ Select.Meter.evaluate_steps k c i r limit t ⟨len,views⟩

theorem terminal_poly {q p : Nat → Nat} (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ terminal (q z) (p z)) :=
  let s := pq.add (PolyBound.const 1)
  let scan := Cost.scan_poly s (PolyBound.const 3)
  let mark := (((Cost.check_poly s s).add (PolyBound.const 2)).add
    ((scan.add scan).add (PolyBound.const 1))).add (PolyBound.const 1)
  (mark.add (pp.add (PolyBound.const 1))).add (PolyBound.const 1)

def viewCost (q h N p u : Nat) := driveBound q h N (terminal q p) u + (h*7+2) + 8

theorem view_poly {q h N p u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ viewCost (q z) (h z) (N z) (p z) (u z)) :=
  ((drive_poly pq ph pn (terminal_poly pq pp) pu).add
    ((ph.mul (PolyBound.const 7)).add (PolyBound.const 2))).add (PolyBound.const 8)

variable (G : Groups m q L) (c : Classifier G.part)
    (hh : 0 < h) (enc : P.DK → Bits n) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Tagged P m n q σ) (B : Code P m n σ)
    (pad : Bits n) (i : Slot q)

def flexViews : Flex.Machine.Code (combine (G.flexAt hh enc fill k (select A) pad i)) :=
  fun idx b ↦
    let v : Fin L × Fin (i.val+1) := finProdFinEquiv.symm idx
    { run := fun ps w pk vs out ↦
        let cache := Cost.Path.table fun l ↦ (⟨enc (out l),4⟩ : Tick _)
        let run := perform (G.profile v.1) (verdictAt c k i v.1) hh (derived enc) fill k A pad
          i (Fin.castLE i.isLt v.2) b ps w pk vs cache.value
        ⟨run.value,run.steps + cache.steps + 8⟩
      correct := by
        intro ps w pk vs out
        simp only [Cost.Path.table_value,perform_value]
        rfl }

def rawViews : Raw.Machine.Code (combine (G.rawAt hh e fill k (B.player (q+1)) pad i)) :=
  fun idx b ↦
    let v : Fin L × Fin (i.val+1) := finProdFinEquiv.symm idx
    let j := Fin.castLE i.isLt v.2
    { run := fun ps w vs out ↦
        perform (G.profile v.1) (verdictAt c k i v.1) hh (plain e) fill k (fixed q B)
          pad i j b ps w (Derived.tags w.1.1.1 j) vs out
      correct := fun ps w vs out ↦ perform_value _ _ _ _ _ _ _ _ _ _ _ ps w _ vs out }

theorem flex_limited (fee : c.Within p) (price : Select.Meter.Actor.Fits A u) :
    Flex.Machine.Limited (flexViews G c hh enc fill k A pad i)
      (viewCost q h (count m q h) p u) := by
  intro idx b ps w pk vs out
  apply Nat.add_le_add_right _ 8
  refine Nat.add_le_add (perform_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (verdict_bound fee k i _) price) ?_
  exact Cost.Path.table_steps (p := 4) fun _ ↦ le_rfl

theorem raw_limited (fee : c.Within p) (price : B.Within (q+1) u) :
    Raw.Machine.Limited (rawViews G c hh e fill k B pad i)
      (viewCost q h (count m q h) p u) := by
  intro idx b ps w vs out
  apply le_trans _ (Nat.le_add_right _ 8)
  apply le_trans _ (Nat.le_add_right _ (h*7+2))
  exact perform_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (verdict_bound fee k i _) (fixed_fits price)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
