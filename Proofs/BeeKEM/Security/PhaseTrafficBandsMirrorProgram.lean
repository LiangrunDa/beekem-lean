module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorSize

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

def total (m q r : Nat) := 2 * width m q r

theorem positive (m q r : Nat) : 0 < total m q r :=
  Nat.mul_pos (by decide) (Bands.positive ..)

theorem total_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (r : Nat) :
    PolyBound (fun z ↦ total (m z) (q z) r) :=
  (PolyBound.const 2).mul (width_poly pm pq r)

abbrev Index (m q r : Nat) := Fin (total m q r)

def parts (j : Index m q r) : Fin 2 × Fin (width m q r) := finProdFinEquiv.symm j
def forward (j : Index m q r) : Bool := decide ((parts j).1 = 1)
def readBook (j : Index m q r) : Book m q r := lookup (parts j).2

def idOf (b : Bool) (c : Book m q r) : Index m q r :=
  finProdFinEquiv ((if b then 1 else 0 : Fin 2),encode c)

theorem parts_id (b : Bool) (c : Book m q r) :
    parts (idOf b c) = ((if b then 1 else 0),encode c) :=
  finProdFinEquiv.symm_apply_apply _

theorem forward_id (b : Bool) (c : Book m q r) : forward (idOf b c) = b := by
  rw [forward,parts_id]
  cases b <;> rfl

theorem read_id (b : Bool) (c : Book m q r) : readBook (idOf b c) = c := by
  rw [readBook,parts_id]
  exact lookup_encode _

theorem pack_unpack (a : Fin (size m q)) : pack (unpack a) = a := by
  simp only [pack,unpack,Equiv.apply_symm_apply,Prod.mk.eta]
  exact finProdFinEquiv.apply_symm_apply _

theorem encode_lookup (a : Fin (width m q r)) : encode (lookup a) = a := by
  rw [encode]
  apply finFunctionFinEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  exact funext fun _ ↦ pack_unpack _

def toggle (b x : Bool) := if b then !x else x

def basis (m q r : Nat) : Online m q (total m q r) where
  initial a x := toggle (forward a) ((raw m q r).initial (parts a).2 x)
  read a i xs := toggle (forward a) ((raw m q r).read (parts a).2 i xs)

def online (m q r : Nat) : Online m q (total m q r) :=
  Guard.program (basis m q r) (feature m q)

def candidate (t : Transcript (User m)) (z : Index m q r) : Mask m q :=
  ((basis m q r).planWith (feature m q).cut).selected z t

def final (t : Transcript (User m)) (z : Index m q r) : Mask m q :=
  ((online m q r).planWith throughRow).selected z t

theorem candidate_eq (t : Transcript (User m)) (z : Index m q r) :
    candidate t z = if forward z then flip (plain t (readBook z)) else plain t (readBook z) := by
  have eq : encode (readBook z) = (parts z).2 := encode_lookup _
  unfold plain
  rw [eq]
  cases h : forward z
  · refine congrArg₂ Mask.mk (funext fun x ↦ ?_) (funext fun i ↦ ?_)
    · exact show toggle (forward z) _ = _ from by rw [h]; rfl
    · exact show toggle (forward z) _ = _ from by rw [h]; rfl
  · refine congrArg₂ Mask.mk (funext fun x ↦ ?_) (funext fun i ↦ ?_)
    · exact show toggle (forward z) _ = _ from by rw [h]; rfl
    · exact show toggle (forward z) _ = _ from by rw [h]; rfl

theorem candidate_id (t : Transcript (User m)) (b : Bool) (c : Book m q r) :
    candidate t (idOf b c) = if b then flip (plain t c) else plain t c := by
  rw [candidate_eq,forward_id,read_id]

theorem selects (actual : Replayed t) {z : Index m q r} {use : Common.Access m}
    (need : Sub (Common.least q use t) (candidate t z))
    (wallet : (candidate t z).OutsideWallet t.log k) :
    ValidMask use k t (final t z) :=
  Guard.valid_for _ _ _ t actual need.1 need.2 wallet

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
