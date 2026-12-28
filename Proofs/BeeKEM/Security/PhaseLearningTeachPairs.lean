module

public import Proofs.BeeKEM.Security.PhaseLearningTeachSingle
public import Proofs.BeeKEM.Security.PhaseLearningTeachReview

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)

def budget (m q B W : Nat → Nat) := fun z ↦ capacity (m z) (q z) (B z) (W z)

def Thin (J : Cuts q N) : Prop := ∀ z i, (J z).right i - (J z).left i ≤ 1

def Pairs : Prop :=
  ∀ z k, 1 ≤ k → ∀ d,
    let run := Pack.Block.ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z))
      (f z) (fun u ↦ stage (J z) k d (A z u))
    let scheme := C z k d
    scheme.Stable ∧ ∀ v ∈ Set.range run, Game.Accept k true v →
      scheme.keep v = true ∧ scheme.Compatible v (scheme.group v) (Set.range run) k

variable {J hh K e S f A C}

theorem Teachable.of_pairs (thin : Thin J) (ok : Pairs J hh K e f A C) :
    Teachable J hh K e S f A C (budget m q B W) (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ (budget m q B W z : ℝ),fun _ ↦ 0,?_,?_,?_⟩
  · intro d
    obtain ⟨stable,pair⟩ := ok z k hk d
    refine Regular.of_compatible stable ?_ ?_ (fun x hx h ↦ (pair x hx h).1)
      (fun x hx h ↦ (pair x hx h).2)
    · exact fun x y r ↦ steady_stage _ _ _ _ (fun _ ↦ false) x y r (J z) d (thin z)
    · exact fun x y ↦ ⟨(x,y),rfl⟩
  · rw [mean_const ((J z).nonempty (bits z))]
  · rw [mean_const ((J z).nonempty (bits z))]

theorem thin_singles (q : Nat → Nat) :
    Thin (N := fun z ↦ q z+1) (q := q) (fun z ↦ Partition.singles (q z)) :=
  fun z i ↦ by simp [Partition.singles,Partition.right,Partition.left]

theorem no_exceptions : UniformSmall (magnitude (fun _ _ ↦ 0)) := by
  refine ⟨_,Negligible.zero,?_⟩
  intro z k _
  simp [magnitude]

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
