module

public import Proofs.BeeKEM.Security.PhaseLearningTeachCheck
public import Proofs.BeeKEM.Security.PhaseLearningTeachMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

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

abbrev TrialsAt (bits q w : Nat → Nat) (z : Nat) :=
  Seed (bits z) (w z) (q z + 1)

noncomputable def omitted {n : Nat} (I : Finset (Fin n)) : ℝ :=
  (Iᶜ.card : ℝ) / n

theorem omitted_eq {n : Nat} (I : Finset (Fin n)) :
    omitted I = (finite (Fin n)).real (I : Set (Fin n))ᶜ := by
  rw [← Finset.coe_compl]
  simp only [omitted,measureReal_def,finite,Measure.uniformOfFinset_apply,Finset.mem_coe,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,Fintype.card_fin,
    ENNReal.toReal_div,ENNReal.toReal_natCast]

def Reviewed (w : Nat → Nat) (R : Records bits m q N (widthOf bits q w))
    (C : Plans bits m q N B W) (p : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k →
    ∃ (keys : Seeds bits q N z → KeysUsed (m z) (q z) (B z) (W z))
      (I : Seeds bits q N z → Finset (TrialsAt bits q w z)),
      (∀ d, check (n := bits z) (w := w z) (Q := q z+1)
        k (C z k d) (R z k d) (keys d) (I d) = true) ∧
      mean (fun d ↦ ((keys d).card : ℝ)) ≤ p z ∧ mean (fun d ↦ omitted (I d)) ≤ err z k

variable {J : Cuts q N} {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {C : Plans bits m q N B W} {err : Amount}
    {X : Drawers P m q h w}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Reviewed.teachable (src : Exact X S)
    (limit : ∀ z u, Game.QueryBound (A z u) (q z+1))
    (ok : Reviewed w (records J hh K e f A X) C p err) :
    Teachable J hh K e S f A C p err := by
  intro z k hk
  obtain ⟨keys,I,pass,size,rare⟩ := ok z k hk
  refine ⟨fun d ↦ ((keys d).card : ℝ),fun d ↦ omitted (I d),?_,size,rare⟩
  intro d
  simp only [omitted_eq]
  exact Checked.regular (Q := q z+1) (src z) (fun u ↦ stage_limit k (J z) d (limit z u))
    ((check_iff (n := bits z) (w := w z) (Q := q z+1) ..).mp (pass d))

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
