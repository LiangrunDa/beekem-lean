module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredFamily
public import Proofs.BeeKEM.Security.PhaseLearningPruneCapFinite
public import Proofs.BeeKEM.Security.PhaseLearningPruneCapProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered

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
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

open HeldOut (Trace)
open Wide.Select.Lottery.Retry (mean_const)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W)

def pool {α : Type} {m : Nat} (q k : Nat) (Y : α → Joint.Pair m) : Set (Trace m) :=
  {v | v ∈ Joint.scored k Y ∧ possible q k v = true}

def Supported (B : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), Feasible (F z k u) k (B z) pool ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Eligible (q z) k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

def Full (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u, Feasible (F z k u) k (B z)
    (pool (q z) k (Joint.outputs J hh K e f A z k u))

def Bounded : Prop :=
  ∃ (r : Nat) (err : Amount), UniformSmall (magnitude err) ∧
    Supported J hh K e S f A F (fun _ ↦ r+2) err

variable {J hh K e S f A F} {r : Nat} {err : Amount}

theorem Full.bounded (ok : Full J hh K e f A F (fun _ ↦ r+2)) :
    Bounded J hh K e S f A F := by
  refine ⟨r,fun _ _ ↦ 0,⟨_, Negligible.zero, fun _ _ _ ↦ by simp [magnitude]⟩,?_⟩
  intro z k hk upper
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk upper u,?_⟩
    have nil : {ω | ¬Eligible (q z) k (pool (q z) k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss
        (fun b win yes ↦ ⟨Joint.contains_pair k a ω b win,yes⟩)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem of_supported (ok : Prune.Supported J hh K e S f A F B err) :
    Supported J hh K e S f A F B err := by
  intro z k hk _
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨xs,good,rare⟩ := each u
  refine ⟨xs,good,le_trans (measureReal_mono ?_) rare⟩
  exact fun _ miss hit ↦ miss fun a win _ ↦ hit a win

theorem eligible_iff {m q k Q : Nat} {xs : Set (Trace m)} {v : Joint.Pair m}
    (len : ∀ b, (v b).log.length ≤ Q) :
    Eligible q k (Cap.short Q xs) v ↔ Eligible q (cap Q k) xs v := by
  have same (b : Bool) : possible q k (v b) = true ↔ possible q (cap Q k) (v b) = true := by
    rw [possible,possible,Common.clear_iff,Common.clear_iff]
    exact exists_congr fun _ ↦ Cap.valid_iff k _ _ (len b)
  constructor
  · exact fun hit b h good ↦ (hit b ((accept_cap k true (len b)).mpr h) ((same b).mpr good)).1
  exact fun hit b h good ↦ ⟨hit b ((accept_cap k true (len b)).mp h) ((same b).mp good),len b⟩

theorem Supported.attains (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Supported J hh K e S f A F (fun _ ↦ r+2) err) (d : Nat) :
    Attains J hh K e S f A (Prune.Exact.plans (Cap.fields F) r d) d (Cap.amount q err) := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z (cap (q z+1) k) (cap_pos _ hk) (cap_le _ _)
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨xs,good,rare⟩ := each u
  refine ⟨_,ready (Cap.feasible good) (Many.limit_pos m q W (r+1) d z) (enough m q W r d z),?_⟩
  change (law _ _).real {ω | ¬Eligible (q z) k (Cap.short (q z+1) xs)
    (Joint.outputs J hh K e f A z k u ω)} ≤ b u
  simp only [eligible_iff (Cap.outputs_length lim J hh K e f z (cap (q z+1) k) u _),
    Cap.outputs_eq lim J hh K e f z k u]
  exact rare

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
