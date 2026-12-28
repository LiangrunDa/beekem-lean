module

public import Proofs.BeeKEM.Security.CommonCostTrack
public import Proofs.BeeKEM.Security.CommonMassFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open Cost (Tick ViewBound)
open IdealSecret
open Meter.Actor (Code Tagged select fixed fixed_fits)
open AllowedTargets (combine)

variable {P : Suite} {σ : Type} {m q n k h L M u p v : Nat}

namespace Checker

def unconditional (m : Nat) : Checker (Mass.any m) where
  run _ := ⟨true,1⟩
  correct _ := rfl

theorem unconditional_within : (unconditional m).Within q 1 := fun _ _ _ ↦ le_rfl

def score (m k : Nat) : Checker (verdict (U := User m) k) where
  run t := (Cost.check t.dag k t.log).both ⟨t.guess,1⟩
  correct _ := rfl

theorem score_within : (score m k).Within q (Cost.checkBound (q+1) (q+1) + 2) :=
  fun _ len views ↦ Nat.add_le_add_right (Nat.add_le_add_right (Cost.check_steps len views) 1) 1

end Checker

namespace Program

variable {J : Design m q k L M} (V : Program J) {permit : Residual.Rule m} (R : Checker permit)

def auditor (r : Fin L) : Checker (Mass.probe J permit r).test where
  run t := ((⟨t.guess,1⟩ : Tick Bool).both (R.run t)).both (V.test r t)
  correct t := by simp only [Tick.both, R.correct, V.test_value, Mass.probe, Bool.and_assoc]

def finalCost (p v : Nat) := 1 + v + 1 + p + 1

theorem auditor_within (limit : V.Within p) (check : R.Within q v) (r : Fin L) :
    (V.auditor R r).Within q (finalCost p v) :=
  fun t len views ↦ Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (check t len views) 1) 1)
    (limit.test r t len views)) 1

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (A : Tagged P m n q σ)
    (pad : Bits n) (idx : Fin (L*(q+1))) (b : Bool) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P) (a : Fin h → Bits n)

def listen : Tick Bool :=
  let z : Fin L × Slot q := finProdFinEquiv.symm idx
  let row := V.build z.1
  let F := { Mass.probe J permit z.1 with mask := row.value }
  let out := perform F (V.auditor R z.1) hh g fill k (Track.labels A) pad z.2 b pool w aux vs a
  ⟨out.value, row.steps + out.steps + 8⟩

theorem listen_value :
    (V.listen R hh g fill A pad idx b pool w aux vs a).value =
      let z : Fin L × Slot q := finProdFinEquiv.symm idx
      if (J.mask z.1).row z.2 then observe (Mass.probe J permit z.1) hh g fill k pad z.2 b pool w
        (Mass.tracked (select A) (Function.update (Derived.tags w.1.1.1) z.2 aux)) vs a
      else full (Mass.probe J permit z.1) hh g fill k (Mass.tracked (select A)) pad z.2.val b w := by
  simp only [listen]
  rw [perform_value,Track.tracked]
  simp only [V.build_value]
  rfl

def probeBound (q h N p v u : Nat) := p + Compile.bound q h N (finalCost p v) (u+4) + 8

theorem listen_steps (limit : V.Within p) (check : R.Within q v) (price : Meter.Actor.Fits A u) :
    (V.listen R hh g fill A pad idx b pool w aux vs a).steps ≤
      probeBound q h (count m q h) p v u := by
  let z : Fin L × Slot q := finProdFinEquiv.symm idx
  let F := { Mass.probe J permit z.1 with mask := (V.build z.1).value }
  exact Nat.add_le_add_right (Nat.add_le_add (limit.build z.1)
    (perform_steps F (V.auditor R z.1) hh g fill k (Track.labels A) pad z.2 b pool w aux vs a
      (V.auditor_within R limit check z.1) (Track.fits A price))) 8

variable (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (B : Code P m n σ)

def rawProbe : Raw.Machine.Code (combine (Mass.rawSet J permit hh e fill (B.player (q+1)) pad)) :=
  fun i bit ↦ {
    run := fun ps side versions out ↦ V.listen R hh (plain e) fill (fixed q B)
      pad i bit ps side (Derived.tags side.1.1.1 (finProdFinEquiv.symm i).2) versions out
    correct := fun ps side versions out ↦ V.listen_value R hh (plain e) fill
      (fixed q B) pad i bit ps side _ versions out }

def flexProbe : Flex.Machine.Code (combine (Mass.flexSet J permit hh enc fill (select A) pad)) :=
  fun i bit ↦ {
    run := fun ps side tag versions out ↦ V.listen R hh (derived enc) fill A pad
      i bit ps side tag versions (enc ∘ out)
    correct := fun ps side tag versions out ↦ V.listen_value R hh (derived enc) fill A pad
      i bit ps side tag versions (enc ∘ out) }

theorem rawProbe_steps (limit : V.Within p) (check : R.Within q v) (price : B.Within (q+1) u) :
    Raw.Machine.Limited (V.rawProbe R hh fill pad e B) (probeBound q h (count m q h) p v u) :=
  fun i bit ps side versions out ↦ V.listen_steps R hh (plain e) fill
    (fixed q B) pad i bit ps side _ versions out limit check (fixed_fits price)

theorem flexProbe_steps (limit : V.Within p) (check : R.Within q v) (price : Meter.Actor.Fits A u) :
    Flex.Machine.Limited (V.flexProbe R hh fill A pad enc) (probeBound q h (count m q h) p v u) :=
  fun i bit ps side tag versions out ↦ V.listen_steps R hh (derived enc) fill
    A pad i bit ps side tag versions (enc ∘ out) limit check price

theorem probe_poly {q h N p v u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pv : PolyBound v) (pu : PolyBound u) :
    PolyBound (fun z ↦ probeBound (q z) (h z) (N z) (p z) (v z) (u z)) :=
  let one := PolyBound.const 1
  let test := ((((one.add pv).add one).add pp).add one)
  (pp.add (Compile.bound_poly pq ph pn test (pu.add (PolyBound.const 4)))).add (PolyBound.const 8)

end Program

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
