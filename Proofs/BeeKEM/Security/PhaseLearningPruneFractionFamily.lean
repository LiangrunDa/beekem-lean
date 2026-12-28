module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFraction

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction

open MeasureTheory
open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord)
open Pack (Feature Labeling)
open Pack.Labeling (Site)
open HeldOut (Trace)
open Joint (limits)
open IdealSecret SingleChallenge Batch.Path
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

def groups (m q W B : Nat → Nat) := fun z ↦ slots (m z) (q z) (W z) (B z)

theorem groups_poly (pm : PolyBound m) (pq : PolyBound q)
    (pW : Lottery.Short W) (pB : PolyBound B) : PolyBound (groups m q W B) :=
  let one := PolyBound.const 1
  let n := (pm.add one).add (pq.add one)
  pB.mul ((n.add (n.add (PolyBound.mul pW (pq.add one)))).add one)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W)

def Supported (B : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), Cover (F z k u) k (B z) pool ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

def Full (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, Cover (F z k u) k (B z)
    (Joint.scored k (Joint.outputs J hh K e f A z k u))

variable {J hh K e S f A F} {err : Amount}

theorem Supported.round (ok : Supported J hh K e S f A F B err) :
    Prune.Supported J hh K e S f A F (groups m q W B) err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,valid,rare⟩ := each u
  exact ⟨pool,valid.round,rare⟩

theorem Supported.positive (ok : Supported J hh K e S f A F B err) :
    ∀ z, 0 < groups m q W B z := by
  intro z
  obtain ⟨_,each,_⟩ := ok z 1 le_rfl
  obtain ⟨_,valid,_⟩ := each ⟨0,(J z).nonempty _⟩
  exact slots_pos _ _ _ valid.1

theorem Supported.of_tables (pos : ∀ z, 0 < B z)
    (ok : Prune.Supported J hh K e S f A F B err) :
    Supported J hh K e S f A F B err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,valid,rare⟩ := each u
  exact ⟨pool,Cover.of_feasible (pos z) valid,rare⟩

theorem supported_iff (pm : PolyBound m) (pq : PolyBound q) (pW : Lottery.Short W) :
    (∃ B, PolyBound B ∧ Supported J hh K e S f A F B err) ↔
      ∃ B, PolyBound B ∧ Prune.Supported J hh K e S f A F B err := by
  constructor
  · rintro ⟨B,pB,ok⟩
    exact ⟨_,groups_poly pm pq pW pB,ok.round⟩
  rintro ⟨B,pB,ok⟩
  exact ⟨_,pB.add (PolyBound.const 1),
    Supported.of_tables (fun _ ↦ Nat.succ_pos _) (Advice.pad ok)⟩

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem Full.round (ok : Full J hh K e f A F B) :
    Prune.Full J hh K e f A F (groups m q W B) :=
  fun z k hk u ↦ (ok z k hk u).round

theorem Full.positive (ok : Full J hh K e f A F B) : ∀ z, 0 < groups m q W B z :=
  fun z ↦ slots_pos _ _ _ (ok z 1 le_rfl ⟨0,(J z).nonempty _⟩).1

theorem Full.of_tables (pos : ∀ z, 0 < B z) (ok : Prune.Full J hh K e f A F B) :
    Full J hh K e f A F B := fun z k hk u ↦ Cover.of_feasible (pos z) (ok z k hk u)

theorem full_iff (pm : PolyBound m) (pq : PolyBound q) (pW : Lottery.Short W) :
    (∃ B, PolyBound B ∧ Full J hh K e f A F B) ↔
      ∃ B, PolyBound B ∧ Prune.Full J hh K e f A F B := by
  constructor
  · rintro ⟨B,pB,ok⟩
    exact ⟨_,groups_poly pm pq pW pB,ok.round⟩
  rintro ⟨B,pB,ok⟩
  refine ⟨_,pB.add (PolyBound.const 1),Full.of_tables (fun _ ↦ Nat.succ_pos _) ?_⟩
  intro z k hk d
  obtain ⟨R,good⟩ := feasible_rules.mp (ok z k hk d)
  apply feasible_rules.mpr
  let T : Fin (B z+1) → Site (m z) (q z) → Bool := Fin.cases (fun _ ↦ false) R
  exact ⟨T,fun v hv ↦
    (good v hv).elim fun i hi ↦ ⟨i.succ,hi⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction
