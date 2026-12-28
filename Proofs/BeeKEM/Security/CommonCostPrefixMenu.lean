module

public import Proofs.BeeKEM.Security.CommonCostPrefixBound
public import Proofs.BeeKEM.Security.CommonAdaptiveReport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open Compile (Source AccessCode Program)
open Adaptive.Meter (empty extra extra_within)
open Adaptive.Meter.Sheet (Builder)
open Driver (logBound log_poly)

variable {P : Suite} {m q h n k L b p : Nat} {X σ : Type}

def capped (C : X → Menu m q L) (use : Access m) (k : Nat) (y : Report X m q) :
    Design m q k L 1 :=
  plan C use k (y.1,y.2.take (logBound m q))

theorem capped_eq (C : X → Menu m q L) (use : Access m) (k : Nat)
    {y : Report X m q} (short : y.2.length ≤ logBound m q) :
    capped C use k y = plan C use k y := by
  rw [capped,List.take_of_length_le short]

def single (r : Fin L) (a : Mask m q) : Builder m q L where
  fallback := ⟨r,1⟩
  initial _ u := ⟨a.initial u,2⟩
  row _ j := ⟨a.row j,2⟩
  ask _ _ := ⟨true,1⟩

theorem single_within (r : Fin L) (a : Mask m q) : (single r a).Within 2 :=
  ⟨by exact Nat.le_succ 1,fun _ _ ↦ le_rfl,fun _ _ ↦ le_rfl,fun _ _ ↦ Nat.le_succ 1⟩

def populate (B : Builder m q L) : Source B.menu :=
  Source.byBits B.initial B.row (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem populate_within {B : Builder m q L} (cheap : B.Within b) :
    (populate B).Within (Source.cache m q b) :=
  Source.byBits_within _ _ _ _ cheap.initial cheap.row

variable {C : Menu m q L} (V : Source C) (log : List (Field m q))

def revise : Source (adjust (log.take (logBound m q)) C) where
  build r :=
    let a := V.build r
    let u := (single r a.value).repair (logBound m q) (log.take (logBound m q))
    let row := (populate u).build r
    ⟨row.value,a.steps + 3 * logBound m q + row.steps + 6⟩
  correct r := by
    simp only [Source.correct]
    exact Builder.repair_mask (single r (C.mask r)) (List.length_take_le _ _) r

def reviseCost (m q b : Nat) :=
  b + 3 * logBound m q + Source.cache m q (Builder.repairCost (logBound m q) 2) + 6

theorem revise_within (cheap : V.Within b) :
    (revise V log).Within (reviseCost m q b) := by
  intro r
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (cheap r) _)
    (populate_within (Builder.repair_steps _ _ _ (single_within _ _)) r)) 6

theorem revise_poly {m q b : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound b) :
    PolyBound (fun z ↦ reviseCost (m z) (q z) (b z)) :=
  let log := log_poly pm pq
  let cache := Source.cache_poly pm pq (Builder.repair_poly log (PolyBound.const 2))
  ((pb.add ((PolyBound.const 3).mul log)).add cache).add (PolyBound.const 6)

section Menus

variable {C : X → Menu m q L} {use : Access m}
    (V : ∀ i, Source (C i)) (U : AccessCode use) (k : Nat)

def program : ∀ y, Program (capped C use k y)
  | (none,_) => empty m q k L 1
  | (some i,t) => (revise (V i) t).program U k

def menuCost (m q L b p : Nat) := Source.price m q L (reviseCost m q b) p + 3

theorem program_within (cheap : ∀ i, (V i).Within b) (read : U.Within p) :
    ∀ y, (program V U k y).Within (menuCost m q L b p)
  | (none,_) => ⟨fun _ ↦ Nat.le_add_left 3 _,
      fun _ _ _ _ ↦ Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)⟩
  | (some i,t) => by
    have ok := (revise (V i) t).within U k (revise_within _ _ (cheap i)) read
    exact ⟨fun r ↦ (ok.build r).trans (Nat.le_add_right _ 3),
      fun r x len views ↦ (ok.test r x len views).trans (Nat.le_add_right _ 3)⟩

theorem menuCost_poly {m q L b p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pb : PolyBound b) (pp : PolyBound p) :
    PolyBound (fun z ↦ menuCost (m z) (q z) (L z) (b z) (p z)) :=
  (Source.price_poly pm pq pl (revise_poly pm pq pb) pp).add (PolyBound.const 3)

end Menus

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter
