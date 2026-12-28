module

public import Proofs.BeeKEM.Security.CommonCostComponent
public import Proofs.BeeKEM.Security.CommonFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open Cost (Tick ViewBound)
open IdealSecret
open Meter.Actor (Code Tagged select fixed fixed_fits)
open AllowedTargets (combine)

variable {P : Suite} {σ : Type} {m q n k h L M u p : Nat}

structure Program (J : Design m q k L M) where
  build : Fin L → Tick (Mask m q)
  test : Fin L → Transcript (User m) → Tick Bool
  build_value : ∀ r, (build r).value = J.mask r
  test_value : ∀ r t, (test r t).value = (J.ok t && J.choose t r)

namespace Program

variable {J : Design m q k L M} (V : Program J)

structure Within (p : Nat) : Prop where
  build : ∀ r, (V.build r).steps ≤ p
  test : ∀ r t, t.log.length ≤ q+1 → ViewBound t.log (q+1) → (V.test r t).steps ≤ p

def checked (r : Fin L) : Checker (cell J r).test where
  run t := ((Cost.check t.dag k t.log).both ⟨t.guess,1⟩).both (V.test r t)
  correct t := by simp only [Tick.both, V.test_value, cell, verdict, Bool.and_assoc]

def last (q p : Nat) := Cost.checkBound (q+1) (q+1) + 2 + p + 1

theorem checked_within (price : V.Within p) (r : Fin L) :
    (V.checked r).Within q (last q p) :=
  fun t len views ↦ Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Cost.check_steps len views) 1) 1)
      (price.test r t len views)) 1

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (A : Tagged P m n q σ)
    (pad : Bits n) (idx : Fin (L*(q+1))) (b : Bool) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P) (a : Fin h → Bits n)

def replay : Tick Bool :=
  let z : Fin L × Slot q := finProdFinEquiv.symm idx
  let row := V.build z.1
  let F := { cell J z.1 with mask := row.value }
  let out := perform F (V.checked z.1) hh g fill k A pad z.2 b pool w aux vs a
  ⟨out.value, row.steps + out.steps + 8⟩

theorem replay_value :
    (V.replay hh g fill A pad idx b pool w aux vs a).value =
      let z : Fin L × Slot q := finProdFinEquiv.symm idx
      if (J.mask z.1).row z.2 then observe (cell J z.1) hh g fill k pad z.2 b pool w
        (select A (Function.update (Derived.tags w.1.1.1) z.2 aux)) vs a
      else full (cell J z.1) hh g fill k (select A) pad z.2.val b w := by
  simp only [replay]
  rw [perform_value]
  simp only [V.build_value]
  rfl

def bound (q h N p u : Nat) := p + Compile.bound q h N (last q p) u + 8

theorem replay_steps (limit : V.Within p) (price : Meter.Actor.Fits A u) :
    (V.replay hh g fill A pad idx b pool w aux vs a).steps ≤ bound q h (count m q h) p u := by
  let z : Fin L × Slot q := finProdFinEquiv.symm idx
  let F := { cell J z.1 with mask := (V.build z.1).value }
  exact Nat.add_le_add_right (Nat.add_le_add (limit.build z.1)
    (perform_steps F (V.checked z.1) hh g fill k A pad z.2 b pool w aux vs a
      (V.checked_within limit z.1) price)) 8

variable (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (B : Code P m n σ)

def raw : Raw.Machine.Code (combine (rawSet J hh e fill (B.player (q+1)) pad)) :=
  fun i bit ↦ {
    run := fun ps side versions out ↦ V.replay hh (plain e) fill (fixed q B)
      pad i bit ps side (Derived.tags side.1.1.1 (finProdFinEquiv.symm i).2) versions out
    correct := fun ps side versions out ↦ V.replay_value hh (plain e) fill
      (fixed q B) pad i bit ps side _ versions out }

def flex : Flex.Machine.Code (combine (flexSet J hh enc fill (select A) pad)) :=
  fun i bit ↦ {
    run := fun ps side tag versions out ↦ V.replay hh (derived enc) fill A pad
      i bit ps side tag versions (enc ∘ out)
    correct := fun ps side tag versions out ↦ V.replay_value hh (derived enc) fill A pad
      i bit ps side tag versions (enc ∘ out) }

theorem rawLimited (limit : V.Within p) (price : B.Within (q+1) u) :
    Raw.Machine.Limited (V.raw hh fill pad e B) (bound q h (count m q h) p u) :=
  fun i bit ps side versions out ↦ V.replay_steps hh (plain e) fill
    (fixed q B) pad i bit ps side _ versions out limit (fixed_fits price)

theorem flexLimited (limit : V.Within p) (price : Meter.Actor.Fits A u) :
    Flex.Machine.Limited (V.flex hh fill A pad enc) (bound q h (count m q h) p u) :=
  fun i bit ps side tag versions out ↦ V.replay_steps hh (derived enc) fill
    A pad i bit ps side tag versions (enc ∘ out) limit price

theorem bound_poly {q h N p u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z) (p z) (u z)) :=
  let len := pq.add (PolyBound.const 1)
  let test := (((Cost.check_poly len len).add (PolyBound.const 2)).add pp).add (PolyBound.const 1)
  (pp.add (Compile.bound_poly pq ph pn test pu)).add (PolyBound.const 8)

end Program

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
