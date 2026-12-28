module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Cost (Tick ViewBound)

variable {L p u : Nat} (B : Fin L → Policy m q) (hh : 0 < h) (k : Nat) (i : Slot q)
    (f : Transcript (User m) → Tick Bool) (a : Fin L) (t : Transcript (User m))

def tableAt := fun a ↦ (B a).atLog t

def list : Listing m q L where
  policy := B
  test a t := (Fold.list (tableAt B t) hh k i f).test a t

theorem sound : (list B hh k i f).Sound k i :=
  fun a t hit ↦ Fold.sound (tableAt B t) hh k i f a t hit

theorem unique : (list B hh k i f).Unique :=
  fun t a b ↦ Fold.unique (tableAt B t) hh k i f t a b

theorem covered_iff (run : Replay.RealLog q hh k t) :
    (list B hh k i f).covered hh k i t ↔
      Screen.Accept k i.val t ∧ (f t).value = true ∧ ∃ a, Covers ((B a).atLog t) hh k i t :=
  Fold.covered_iff (tableAt B t) hh k i f t run

variable (R : ∀ a, Reader (B a))

def table : Tick (Fin L → Mask m q) :=
  Cost.Path.table fun a ↦
    let x := (R a).run t
    ⟨(B a).mask x.value,x.steps + (m+q+6)⟩

theorem table_value : (table B t R).value = tableAt B t := by
  simp only [table,Cost.Path.table_value,Reader.correct]
  rfl

def read : Tick Bool :=
  let data := table B t R
  let check := Fold.read data.value hh k i f a t
  ⟨check.value,data.steps + check.steps + 3⟩

def checks : Checks (list B hh k i f) := fun a ↦
  ⟨R a,⟨fun t ↦ read B hh k i f a t R,fun t ↦ by
    simp only [read,table_value]
    rfl⟩⟩

def readFee (m q h L p u : Nat) :=
  u + (L * (u+(m+q+6)+3) + 2 + Fold.readFee m q h L p + 3)

theorem read_steps (fast : ∀ t : Transcript (User m), t.log.length ≤ q+1 →
      ViewBound t.log (q+1) → (f t).steps ≤ p)
    (cheap : ∀ a, (R a).Within u) :
    (checks B hh k i f R).Within (readFee m q h L p u) := by
  intro a
  refine ⟨fun t len views ↦ (cheap a t len views).trans (Nat.le_add_right _ _),?_⟩
  intro t len views
  apply le_trans _ (Nat.le_add_left _ u)
  have tab : (table B t R).steps ≤ L * (u+(m+q+6)+3) + 2 :=
    Cost.Path.table_steps fun j ↦ Nat.add_le_add_right (cheap j t len views) _
  exact Nat.add_le_add_right (Nat.add_le_add tab
    (Fold.read_steps _ _ _ _ _ _ _ len views (fast t len views))) 3

theorem read_poly {m q h L p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ readFee (m z) (q z) (h z) (L z) (p z) (u z)) :=
  let slot := (pu.add ((pm.add pq).add (PolyBound.const 6))).add (PolyBound.const 3)
  let tab := (pl.mul slot).add (PolyBound.const 2)
  pu.add ((tab.add (Fold.read_poly pm pq ph pl pp)).add (PolyBound.const 3))

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
