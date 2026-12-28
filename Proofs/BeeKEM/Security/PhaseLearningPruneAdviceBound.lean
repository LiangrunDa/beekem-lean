module

public import Proofs.BeeKEM.Security.PhaseLearningPruneAdvice
public import Proofs.BeeKEM.Security.PhaseByKeyMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open scoped ENNReal
open Pack.Keyed (Policy)
open Pack.Keyed (publicTable publicData)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames read_all)
open Residual (rawTotal flexTotal)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

local notation "Literal" => fun z ↦ Note (bits z) (m z) (q z) (N z) (B z) (W z)

variable (J : Cuts q N) (F : Fields bits m q N W) (pos : ∀ z, 0 < B z)

section Tests

variable (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))

def original (A : Actors P bits m) (z k : Nat) (a : (Literal) z) :=
  (policy F pos z k a (P z) (h z)).original (hh z) (fill z) k (pad z) (e z)
    (stage (J z) k a.1 (A z)) false

def exported (enc : ∀ z, (P z).DK → Bits (bits z))
    (A : Derived.Actors P bits m q) (z k : Nat) (a : (Literal) z) :=
  Policy.exported (fun _ ↦ policy F pos z k a (P z) (h z)) (hh z) (fill z) k (pad z)
    (e z) (enc z) (fun t ↦ stage (J z) k a.1 (A z t)) false

def rawTests (A : Actors P bits m) (a : Notes bits m q N B W) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ B z * Wide.budget q z) :=
  fun z k ↦ original J F pos hh e fill pad A z k (a z)

def flexTests (enc : ∀ z, (P z).DK → Bits (bits z))
    (A : Derived.Actors P bits m q) (a : Notes bits m q N B W) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ B z * Wide.budget q z) :=
  fun z k ↦ exported J F pos hh e fill pad enc A z k (a z)

end Tests

def Estimate (N q h B : Nat → Nat) {X : Nat → Type} (a err : Amount)
    (test : ∀ z, Nat → X z → ℝ) : Prop :=
  ∀ z k, 1 ≤ k → ∃ x, |a z k / (N z : ℝ)| ≤ err z k +
    |2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z * test z k x|

theorem Estimate.reduce {N q h B : Nat → Nat} {X : Nat → Type} [∀ z, Fintype (X z)]
    {a err : Amount} {test : ∀ z, Nat → X z → ℝ}
    (le : Estimate N q h B a err test) (pq : PolyBound q) (ph : PolyBound h)
    (pb : PolyBound B) (pn : PolyBound N) (positive : ∀ z, 0 < N z)
    (rare : UniformSmall (magnitude err))
    (fit : ∀ f : ∀ z, X z, UniformSmall (magnitude fun z k ↦ test z k (f z))) :
    UniformSmall (magnitude a) := by
  have inh (z : Nat) : Nonempty (X z) := ⟨(le z 1 le_rfl).choose⟩
  let cost (z k : Nat) (x : X z) := 2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z * test z k x
  have all := uniform_notes inh (fun z k x ↦ ENNReal.ofReal |cost z k x|)
    (fun f ↦ Phase.Auto.charge_small pq ph pb (fit f))
  apply Phase.Auto.restore positive pn
  apply (rare.add all).mono
  intro z k hk
  obtain ⟨x,hx⟩ := le z k hk
  refine le_trans ?_ (add_le_add_right (le_iSup (fun y ↦ ENNReal.ofReal |cost z k y|) x) _)
  rw [magnitude,magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hx.trans (add_le_add_left (le_abs_self _) _))

theorem subtract {a d r g : ℝ} (eq : a = g + d) (le : |g| ≤ r) : |a| - r ≤ |d| := by
  rw [eq,sub_le_iff_le_add']
  exact (abs_add_le _ _).trans (add_le_add_left le _)

variable (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    {err : Amount}
include v room independent

theorem raw_estimate {A : Actors P bits m} (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) F B err) :
    Estimate N q h B (rawTotal m q h hh K e S A) err
      (fun z k x ↦ rawDelta (Plain.inputs m q h S bits z)
        (original J F pos hh e fill pad A z k x)) := by
  intro z k hk
  rw [rawTotal,raw_rate (J z) _ _ _ _ k (limit z)]
  obtain ⟨a,ha⟩ := witness pos ok z k hk
    (fun d ↦ diff (Plain.rate (q := q z) (hh z) (K z) (e z) (S z) (stage (J z) k d (A z)) k))
  let D := policy F pos z k a (P z) (h z)
  have eq := D.raw_signed (hh := hh z) (e := e z) k (fill z) (pad z) (v z) (room z)
    (independent z) (stage_limit k (J z) a.1 (limit z)) (read_all _)
  have gap := Joint.gap_le (hh := hh z) (K := K z) (e := e z)
    Data.unchanged (fun _ ↦ stage (J z) k a.1 (A z)) (S z)
    (Policy.profile (fun _ ↦ D)) publicTable (D.plainDesign k)
    (fun x t ↦ (D.ok (table x) k t).symm)
  exact ⟨a,ha.trans (add_le_add_right (subtract eq gap) _)⟩

theorem flex_estimate {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A F B err) :
    Estimate N q h B (flexTotal hh K e S A enc decode) err
      (fun z k x ↦ flexDelta (Plain.inputs m q h S bits z)
        (exported J F pos hh e fill pad enc A z k x)) := by
  intro z k hk
  rw [flexTotal,flex_rate (J z) _ _ _ _ k _ _ (limit z)]
  obtain ⟨a,ha⟩ := witness pos ok z k hk
    (fun d ↦ diff (Derived.rate (hh z) (K z) (e z) (enc z) (decode z) (S z)
      (fun t ↦ stage (J z) k d (A z t)) k))
  let D := fun _ : Wide.Slot (q z) → (P z).PK ↦ policy F pos z k a (P z) (h z)
  have eq := Policy.flex_signed (hh := hh z) k (fill z) (pad z) (v z) (room z)
    (independent z) D (parse z) (uniformKey z) (fun t ↦ stage_limit k (J z) a.1 (limit z t))
    (fun _ ↦ read_all _)
  have gap := Joint.gap_le (hh := hh z) (K := K z) (e := e z)
    (Derived.transform (enc z) (decode z)) (fun t ↦ stage (J z) k a.1 (A z t)) (S z)
    (Policy.profile D) publicData (Policy.tagDesign D k)
    (fun x t ↦ ((D (Derived.tags x)).ok (table x) k t).symm)
  exact ⟨a,ha.trans (add_le_add_right (subtract eq gap) _)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice
