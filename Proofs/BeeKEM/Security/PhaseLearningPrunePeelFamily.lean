module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeel
public import Proofs.BeeKEM.Security.PhaseLearningPruneCapSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open MeasureTheory
open Batch.Path (Sources)
open Residual (Amount magnitude)
open Lottery.Retry (mean mean_const)

variable {P : Nat → Suite} {bits m q N W h B : Nat → Nat}

abbrev Actions (bits m q N : Nat → Nat) := ∀ z, Nat → Seeds bits q N z → Action (m z)

def passes (m q B W : Nat → Nat) (d z : Nat) := Polar.blocks (trials m q B W d z * 2)
def groups (m q B W : Nat → Nat) (d z : Nat) := B z * passes m q B W d z

theorem positive (m q W : Nat → Nat) (pos : ∀ z, 0 < B z) (d z : Nat) :
    0 < groups m q B W d z := Nat.mul_pos (pos z) (Polar.blocks_pos _)

theorem enough (m q B W : Nat → Nat) (d z : Nat) :
    trials m q (groups m q B W d) W d z * 2 < 2 ^ passes m q B W d z := by
  let r := passes m q B W d z
  let a := B z * (m z+1+(q z+1)*W z)
  have increase : r*a + (z+1) ≤ r * (a + (z+1)) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Polar.blocks_pos _)) _
  refine lt_of_le_of_lt ?_ (Polar.large (trials m q B W d z * 2))
  have scaled := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (scale d z) increase)
  change scale d z * ((B z*r)*(m z+1+(q z+1)*W z)+(z+1)) * 2 ≤ r*(scale d z*(a+(z+1))*2)
  rw [Nat.mul_comm (B z) r,Nat.mul_assoc r (B z)]
  exact scaled.trans_eq (by ac_rfl)

theorem groups_poly (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B)
    (pW : PolyBound W) (d : Nat) : PolyBound (groups m q B W d) :=
  let log := ((trials_poly pm pq pB pW d).mul (PolyBound.const 2)).clog_two
  pB.mul (((PolyBound.const 2).mul log).add (PolyBound.const 3))

def plans (F : Fields bits m q N W) (C : Actions bits m q N) (pos : ∀ z, 0 < B z) (d : Nat) :
    Plans bits m q N (groups m q B W d) W :=
  fun z k u ↦ plan (F z k u) (C z k u) (positive m q W pos d z)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W) (C : Actions bits m q N)

def Full (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, Good (F z k u) k (B z)
    (Joint.scored k (Joint.outputs J hh K e f A z k u)) (C z k u)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def Supported (S : ∀ z, Sources (P z) Unit) (B : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), Good (F z k u) k (B z) pool (C z k u) ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

variable {J hh K e f A F C} {S : ∀ z, Sources (P z) Unit} {err : Amount}

theorem Full.supported (ok : Full J hh K e f A F C B) :
    Supported J hh K e f A F C S B (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk u,?_⟩
    have empty : {ω | ¬ Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) empty).trans measureReal_empty)
  rw [mean_const ((J z).nonempty (bits z))]

theorem Supported.attains (ok : Supported J hh K e f A F C S B err)
    (pos : ∀ z, 0 < B z) (d : Nat) :
    Attains J hh K e S f A (plans F C pos d) d err := by
  intro z k hk
  obtain ⟨b,each,avg⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,avg⟩
  obtain ⟨pool,good,miss⟩ := each u
  exact ⟨_,good.ready (pos z) (enough m q B W d z) (positive m q W pos d z),miss⟩

def clipped (C : Actions bits m q N) : Actions bits m q N :=
  fun z k ↦ C z (cap (q z+1) k)

theorem clipped_eq (C : Actions bits m q N) (z k : Nat) :
    clipped C z k = clipped C z (cap (q z+1) k) := by
  unfold clipped
  rw [Cap.idempotent]

theorem Good.shorten {m q W B k Q : Nat} {F : Feature m q W}
    {pool : Set (Trace m)} {C : Action m} (h : Good F (cap Q k) B pool C) :
    Good F k B (Cap.short Q pool) C := by
  constructor
  · exact fun n Y v on ↦ h.gain n Y v (fun i yes ↦ (on i yes).1)
  intro n Y v on i j hi hj
  have hi' := (on i ((Bool.and_eq_true ..).mp hi).1).2
  have hj' := (on j ((Bool.and_eq_true ..).mp hj).1).2
  rw [Cap.edge_eq _ _ hi' hj']
  exact h.free n Y v (fun a yes ↦ (on a yes).1) i j hi hj

theorem Supported.cap (ok : Supported J hh K e f A F C S B err)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) :
    Supported J hh K e f A (Cap.fields F) (clipped C) S B (Cap.amount q err) := by
  intro z k hk
  obtain ⟨b,each,avg⟩ := ok z (Phase.cap (q z+1) k) (cap_pos _ hk)
  refine ⟨b,fun u ↦ ?_,avg⟩
  obtain ⟨pool,good,miss⟩ := each u
  refine ⟨_,good.shorten,?_⟩
  simp only [Cap.outputs_eq lim J hh K e f z k u,
    Cap.eligible_iff (Cap.outputs_length lim J hh K e f z (Phase.cap (q z+1) k) u _)]
  exact miss

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel
