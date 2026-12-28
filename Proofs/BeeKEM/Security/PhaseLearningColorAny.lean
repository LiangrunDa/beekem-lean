module

public import Proofs.BeeKEM.Security.PhaseLearningColorFamily
public import Proofs.BeeKEM.Security.PhaseLearningColorUnion
public import Proofs.BeeKEM.Security.PhaseLearningColorRadius

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open IdealSecret Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling)
open Pack.Labeling (Palette Limits Site)
open HeldOut (Trace)
open Phase.Auto (Cuts)

section One

variable {m q B W k R p : Nat} {pool : Set (Trace m)}
    {C : Teach.Plan m q B W} {F : Feature m q W} {D : Palette m q B}

theorem bridged_iff (ok : (labels C pool).Bridged) :
    Feasible C k pool ↔ (labels C pool).WalletPairs k :=
  feasible_iff.trans ok.clear_iff

theorem by_bridge (pos : 0 < B) (merge : (labels (classify D pos F k) pool).Bridged)
    (fit : ∀ v ∈ pool, D.Fits (limits F k v)) :
    Feasible (classify D pos F k) k pool := by
  let S := labels (classify D pos F k) pool
  exact (bridged_iff merge).mpr (D.pairs (S := S) (k := k) fun a ↦ fit a.1 a.2)

theorem by_direct (pos : 0 < B) (fit : ∀ v ∈ pool, D.Direct (limits F k v)) :
    Feasible (classify D pos F k) k pool :=
  feasible_iff.mpr (D.direct_clear (S := cohort F pool) (k := k) fun a ↦ fit a.1 a.2)

theorem by_lookup (pos : 0 < B) {rule : Fin B → Site m q → Bool}
    (fit : ∀ v ∈ pool, ∃ i, (limits F k v).Valid (rule i)) :
    Feasible (classify (Palette.lookup pos rule) pos F k) k pool :=
  by_direct pos fun v hv ↦ (Palette.lookup_iff _ _ _).mpr (fit v hv)

theorem by_radius {base : Site m q → Bool}
    (fit : ∀ v ∈ pool, ∃ M, ValidMask (Common.all m) k v M ∧
      Neighborhood.distance ((limits F k v).mask base) M ≤ R) :
    Feasible (classify (Palette.radius R base) (Neighborhood.positive m q R) F k) k pool :=
  by_direct _ fun v hv ↦ (Palette.radius_iff _ _).mpr (fit v hv)

theorem by_around {bank : Fin p → Site m q → Bool} (pos : 0 < p)
    (fit : ∀ v ∈ pool, ∃ i M, ValidMask (Common.all m) k v M ∧
      Neighborhood.distance ((limits F k v).mask (bank i)) M ≤ R) :
    Feasible (classify (Palette.around R pos bank)
      (Nat.mul_pos pos (Neighborhood.positive m q R)) F k) k pool :=
  by_direct _ fun v hv ↦ (Palette.around_iff _ _ _).mpr (fit v hv)

end One

section Family

variable {P : Nat → Suite} {bits m q h N B W : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {D : Palettes bits m q N B}
    {F : Fields bits m q N W} {pos : ∀ z, 0 < B z}

theorem Solvable.of_direct
    (fit : ∀ z k, 1 ≤ k → ∀ d, ∀ v ∈ scored k (outputs J hh K e f A z k d),
      (D z k d).Direct (limits (F z k d) k v)) :
    Solvable J hh K e f A (classified D pos F) :=
  fun z k hk d ↦ by_direct (pos z) (fit z k hk d)

theorem Solvable.of_bridge
    (ok : ∀ z k, 1 ≤ k → ∀ d,
      let pool := scored k (outputs J hh K e f A z k d)
      (labels (classify (D z k d) (pos z) (F z k d) k) pool).Bridged ∧
        ∀ v ∈ pool, (D z k d).Fits (limits (F z k d) k v)) :
    Solvable J hh K e f A (classified D pos F) :=
  fun z k hk d ↦ by_bridge (pos z) (ok z k hk d).1 (ok z k hk d).2

end Family

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
