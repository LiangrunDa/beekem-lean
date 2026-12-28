module

public import Proofs.BeeKEM.Security.PhaseLearningValidationMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N w p t B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Method Criterion need Certified Realizes Exact)

def same (m q bits N t : Nat → Nat) : Method bits m q N t :=
  fun z k _ ↦ Any (handles (q z) k)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Audit bits q N)
    (X : Drawers P m q h w)

def Packed (p : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ (a b : Seeds bits q N z → ℝ),
    (∀ r, let G := generate (m z) (q z) (h z) (hh z) (K z) (e z)
          let stageA := fun u ↦ stage (J z) k r (A z u)
          let run := Pack.Block.ideal k G (f z) stageA
          ∃ (good : Set (Transcript (User (m z)))) (D d : Nat),
            Packing good (handles (q z) k) D ∧
            (if C z k r then d = 1 else ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
              Public.Branching (stageA (Derived.tags x)) d) ∧
            (d : ℝ) * D ≤ a r ∧ d *
              (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
                (run ⁻¹' (need k (C z k r) \ good)) ≤ b r) ∧
    mean a ≤ p z ∧ mean b ≤ err z k

variable {J hh K e S f A C X} {err : Amount}

theorem Packed.certified (t : Nat → Nat) (pack : Packed J hh K e S f A C p err) :
    HeldOut.Certified J hh K e S f A C (same m q bits N t) p err := by
  intro z k hk
  obtain ⟨a,b,all,g,hb⟩ := pack z k hk
  refine ⟨a,b,?_,g,hb⟩
  intro r
  obtain ⟨good,D,d,ac,tail⟩ := all r
  exact ⟨good,D,d,ac.limit _,tail⟩

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem realizes (pw : ∀ z, 0 < w z) (pt : ∀ z, 0 < t z) :
    Realizes J hh K e f A (same m q bits N t) X
      (fun i ↦ ByKey.lift (original (fromTrace P h (records J hh K e f A X))
        (width_pos bits q pw) pt i)) := by
  intro z k hk r s ω hit
  obtain ⟨j,ok⟩ := hit
  let Y := records J hh K e f A X z k r
  let v := Pack.Block.ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (f z) (fun u ↦ stage (J z) k r (A z u)) ω
  apply (qualifies (constant (P z) (q z) (h z) Y) (width_pos bits q pw z)
    (pt z) k ω.1 v s).mpr
  exact ⟨j,ok⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Replay
