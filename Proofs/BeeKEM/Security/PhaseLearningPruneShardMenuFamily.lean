module

public import Proofs.BeeKEM.Security.PhaseLearningPruneShardMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount)

namespace Menu

abbrev Menus (bits m q N L W H : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Menu (m z) (q z) (L z) (W z) (H z)

variable {bits m q h N L W H : Nat → Nat}

def plans (M : Menus bits m q N L W H) (r d : Nat) :
    Plans bits m q N (groups m q L W r d) W :=
  fun z k a ↦ (M z k a).plan r _ (limit_pos m q L W r d z)

variable {P : Nat → Suite}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (M : Menus bits m q N L W H)

def Supported (r : Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), (∃ i, Buckets ((M z k u).rule i) k (r+2) pool) ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

def Full (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, ∃ i, Buckets ((M z k u).rule i) k (r+2)
    (Joint.scored k (Joint.outputs J hh K e f A z k u))

variable {J hh K e S f A M} {r : Nat} {err : Amount}

theorem supported_iff :
    Supported J hh K e S f A M r err ↔
      ∃ c : ∀ z, Nat → Seeds bits q N z → Fin (H z),
        Shard.Supported J hh K e S f A (fun z k u ↦ (M z k u).rule (c z k u)) r err := by
  constructor
  · intro ok
    have each (z k : Nat) : ∃ c : Seeds bits q N z → Fin (H z), 1 ≤ k →
        ∃ b : Seeds bits q N z → ℝ,
          (∀ u, ∃ pool : Set (Trace (m z)), Buckets ((M z k u).rule (c u)) k (r+2) pool ∧
            (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
              {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
          mean b ≤ err z k := by
      by_cases hk : 1 ≤ k
      · obtain ⟨b,good,small⟩ := ok z k hk
        choose pool picks rare using good
        choose c valid using picks
        exact ⟨c,fun _ ↦ ⟨b,fun u ↦ ⟨pool u,valid u,rare u⟩,small⟩⟩
      · exact ⟨fun u ↦ (M z k u).fallback,fun h ↦ (hk h).elim⟩
    choose c h using each
    exact ⟨c,h⟩
  · rintro ⟨c,ok⟩ z k hk
    obtain ⟨b,each,price⟩ := ok z k hk
    refine ⟨b,fun u ↦ ?_,price⟩
    obtain ⟨pool,task,rare⟩ := each u
    exact ⟨pool,⟨c z k u,task⟩,rare⟩

theorem Full.supported (ok : Full J hh K e f A M r) :
    Supported J hh K e S f A M r (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk u,?_⟩
    have nil : {ω | ¬Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem Supported.attains (ok : Supported J hh K e S f A M r err) (d : Nat) :
    Attains J hh K e S f A (plans M r d) d err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,(M z k u).ready (limit_pos m q L W r d z) (enough m q L W r d z) task,rare⟩

end Menu

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard
