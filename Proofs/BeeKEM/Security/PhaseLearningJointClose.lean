module

public import Proofs.BeeKEM.Security.PhaseLearningJointAt
public import Proofs.BeeKEM.Security.PhaseLearningJointAccount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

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
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (magnitude rawTotal flexTotal)
open ByKey (Reads)
open Randomize (product avg)
open Phase.Auto (BoundAt Estimate)
variable {w : Nat → Nat} {d : Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

noncomputable def perStage (N : Nat → Nat) (a : Residual.Amount) : Residual.Amount :=
  fun z k ↦ a z k / (N z : ℝ)

theorem perStage_iff {a : Residual.Amount} (pos : ∀ z, 0 < N z) (pn : PolyBound N)
    {b : Residual.Amount} (eq : Residual.Close (perStage N a) b) :
    UniformSmall (magnitude a) ↔ UniformSmall (magnitude b) := by
  rw [← eq.iff_small]
  refine ⟨fun small ↦ small.mono fun z k _ ↦ ?_,Phase.Auto.restore pos pn⟩
  have ge : (1 : ℝ) ≤ N z := by exact_mod_cast pos z
  apply ENNReal.ofReal_le_ofReal
  rw [perStage,abs_div,Nat.abs_cast]
  exact div_le_self (abs_nonneg _) ge

variable (J : Cuts q N)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

variable (pw : ∀ z, 0 < w z) (pb : PolyBound B)
include v pm pq ph room pw pb

theorem raw_close (U : Nat → ByKey.Original P bits m q h N B) {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : ∀ i, Reads J (ByKey.lift (U i)) (fun z _ ↦ A z))
    (G : OriginalGames m q h (product w (Phase.width bits q N B)) S e)
    (fit : G.Runs (Randomize.raw w (fun i ↦ ByKey.rawTests J (U i) hh e fill pad A) false)) :
    Residual.Close (perStage N (rawTotal m q h hh K e S A))
      (avg w (fun i ↦ averageBalance J
        (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))) := by
  let D := fun i ↦ ByKey.rawTests J (U i) hh e fill pad A
  have alg : Randomize.Aligned D e := fun i ↦ ByKey.raw_shape J (U i) hh e fill pad A
  have tiny := Phase.Auto.charge_small pq ph pb
    (Randomize.raw_small (D := D) v pm pq ph G alg false fit)
  apply tiny.mono
  intro z k hk
  let a := perStage N (rawTotal m q h hh K e S A) z k
  let b := fun i ↦ averageBalance J
    (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) z k
  have eq := raw_average (Plain.inputs m q h S bits z) (B := B z)
    (Nat.mul_pos (J z).positive (Nat.pow_pos (by decide : 0 < 2))) rfl
    (pw z) (fun i ↦ D i.val false z k) (fun _ ↦ a) (fun i ↦ b i.val)
    (fun i ↦ raw_account (hh := hh) (e := e) J fill pad v room G.independent
      (U i.val) limit (reads i.val) z k hk)
  rw [Lottery.Retry.mean_const (pw z)] at eq
  change ENNReal.ofReal |a - mean (fun i : Fin (w z) ↦ b i.val)| ≤ _
  rw [eq,add_sub_cancel_left]
  exact le_rfl

theorem flex_close (U : Nat → ByKey.Tagged P bits m q h N B) {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : ∀ i, Reads J (U i) A)
    (G : DerivedGames m q h S enc)
    (fit : G.Runs (Randomize.flex w (fun i ↦ ByKey.flexTests J (U i) hh e enc fill pad A) false)) :
    Residual.Close (perStage N (flexTotal hh K e S A enc decode))
      (avg w (fun i ↦ averageBalance J
        (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A)) := by
  let D := fun i ↦ ByKey.flexTests J (U i) hh e enc fill pad A
  have tiny := Phase.Auto.charge_small pq ph pb
    (Randomize.flex_small (D := D) v pm pq ph G false fit)
  apply tiny.mono
  intro z k hk
  let a := perStage N (flexTotal hh K e S A enc decode) z k
  let b := fun i ↦ averageBalance J
    (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A z k
  have eq := flex_average (Plain.inputs m q h S bits z) (B := B z)
    (Nat.mul_pos (J z).positive (Nat.pow_pos (by decide : 0 < 2))) rfl
    (pw z) (fun i ↦ D i.val false z k) (fun _ ↦ a) (fun i ↦ b i.val)
    (fun i ↦ flex_account (hh := hh) (e := e) J fill pad v room G.independent
      (U i.val) parse G.uniformKey limit (reads i.val) z k hk)
  rw [Lottery.Retry.mean_const (pw z)] at eq
  change ENNReal.ofReal |a - mean (fun i : Fin (w z) ↦ b i.val)| ≤ _
  rw [eq,add_sub_cancel_left]
  exact le_rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
