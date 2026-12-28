module

public import Proofs.BeeKEM.Security.PhaseLearningColorCostSearch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open IdealSecret Wide Wide.Select Wide.Select.Common
open Pack.Labeling (Palette)
open Phase.Auto (Cuts)
open Teach.Meter (Codes Fast)

variable {P : Nat → Suite} {bits m q h N B W p u : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {D : Palettes bits m q N B}
    {F : Fields bits m q N W} {pos : ∀ z, 0 < B z}

def searched (D : Palettes bits m q N B) (pos : ∀ z, 0 < B z) : Palettes bits m q N B :=
  fun z k d ↦ Palette.lookup (pos z) (D z k d).label

theorem Solvable.of_lookup
    (fit : ∀ z k, 1 ≤ k → ∀ d, ∀ v ∈ scored k (outputs J hh K e f A z k d),
      ∃ i, (limits (F z k d) k v).Valid ((D z k d).label i)) :
    Solvable J hh K e f A (classified (searched D pos) pos F) :=
  fun z k hk d ↦ by_lookup (pos z) (fit z k hk d)

namespace Meter.Color

def lookupCodes (pos : ∀ z, 0 < B z) (R : Features F) (U : Programs D) :
    Codes (classified (searched D pos) pos F) :=
  fun z k d ↦
    let r := R z k d
    let x := U z k d
    ⟨x.value.search (pos z) r.value k,r.steps+x.steps+3⟩

theorem lookup_fast (pos : ∀ z, 0 < B z) {R : Features F} {U : Programs D}
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B)
    (pp : PolyBound p) (pu : PolyBound u) (quick : Quick R p) (ready : Ready U u) :
    Fast (lookupCodes pos R U) := by
  refine ⟨_,(((pp.add pu).add (PolyBound.const 3)).add (Program.search_poly pm pq pb pp pu)),?_⟩
  intro z k hk d
  obtain ⟨loadR,short⟩ := quick z k hk d
  obtain ⟨loadU,cheap⟩ := ready z k hk d
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add loadR loadU) 3).trans (Nat.le_add_right _ _),
    code_mono (Program.search_within _ (pos z) _ k cheap short) (Nat.le_add_left _ _)⟩

end Meter.Color

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
