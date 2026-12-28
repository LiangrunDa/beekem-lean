module

public import Proofs.BeeKEM.Security.PhaseLearningColorPaint
public import Proofs.BeeKEM.Security.PhaseLearningColorSignals
public import Proofs.BeeKEM.Security.PhaseLearningColorSparse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord size)
open Pack (Feature Labeling)
open Pack.Labeling (Palette Limits Site Buckets)
open HeldOut (Trace)

variable {m q B W k d R p : Nat} {pool : Set (Trace m)} {F : Feature m q W}

def cohort (F : Feature m q W) (pool : Set (Trace m)) : Labeling pool m q 1 :=
  F.data Subtype.val (fun _ ↦ 0) (Common.all m)

theorem Keeps.cut (ok : Keeps F pool) : (cohort F pool).ConsistentCut :=
  Labeling.Coherent.of_feature (F := F) rfl (fun a b _ ↦ ok a.1 a.2 b.1 b.2)

theorem individual_iff : (cohort F pool).Individual k ↔ ∀ v ∈ pool, Possible q k v := by
  have aux (v : Trace m) : (Common.least q (Common.all m) v).OutsideWallet v.log k ↔
      Possible q k v :=
    Common.least_valid_iff_wallet.symm.trans Common.exists_valid_iff_least.symm
  exact ⟨fun h v hv ↦ (aux v).mp (h ⟨v,hv⟩),fun h a ↦ (aux a.1).mpr (h a.1 a.2)⟩

theorem sound_iff (v : Trace m) : (limits F k v).Sound ↔ Possible q k v := by
  have eq := Labeling.limits_sound_iff (S := cohort F {v}) (k := k)
  rw [individual_iff] at eq
  constructor
  · intro h
    apply eq.mp _ v rfl
    rintro ⟨x,hx⟩
    obtain rfl : x = v := hx
    exact h
  intro h
  apply eq.mpr _ ⟨v,rfl⟩
  rintro x hx
  obtain rfl : x = v := hx
  exact h

def signals (F : Feature m q W) (watch : Fin d → Coord m q) :
    Teach.Plan m q (2 ^ d) W :=
  ⟨by positivity,F,fun _ ↦ true,Labeling.fingerprint (Common.all m) watch⟩

theorem signals_iff {watch : Fin d → Coord m q} (keep : Keeps F pool)
    (attend : (cohort F pool).Attentive k watch) :
    Feasible (signals F watch) k pool ↔ ∀ v ∈ pool, Possible q k v :=
  feasible_iff.trans ((attend.clear_iff keep.cut).trans individual_iff)

theorem by_sparse {base : Site m q → Bool} (keep : Keeps F pool)
    (ok : ∀ v ∈ pool, Possible q k v ∧ ((limits F k v).errors base).length ≤ R) :
    Feasible (classify (Palette.sparse R base) (Neighborhood.positive m q R) F k) k pool :=
  by_palette _ keep fun v hv ↦ (Palette.sparse_iff _ _ _).mpr
    ⟨(sound_iff _).mpr (ok v hv).1,(ok v hv).2⟩

theorem by_near {bank : Fin p → Site m q → Bool} (pos : 0 < p) (keep : Keeps F pool)
    (ok : ∀ v ∈ pool, Possible q k v ∧
      ∃ i, ((limits F k v).errors (bank i)).length ≤ R) :
    Feasible (classify (Palette.near R pos bank)
      (Nat.mul_pos pos (Neighborhood.positive m q R)) F k) k pool :=
  by_palette _ keep fun v hv ↦ (Palette.near_iff _ _ _ _).mpr
    ⟨(sound_iff _).mpr (ok v hv).1,(ok v hv).2⟩

theorem by_buckets {bank : Fin p → Buckets m q d} (pos : 0 < p) (keep : Keeps F pool)
    (ok : ∀ v ∈ pool, ∃ i, (bank i).Separated (limits F k v)) :
    Feasible (classify (Buckets.bank pos bank) (by positivity) F k) k pool :=
  by_palette _ keep fun v hv ↦ (Buckets.bank_iff _ _ _).mpr (ok v hv)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
