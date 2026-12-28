module

public import Proofs.BeeKEM.PPT.Frontier.RecordPlan
public import Proofs.BeeKEM.PPT.Frontier.RecordSparse
public import Proofs.BeeKEM.PPT.Frontier.RecordMean
public import Proofs.BeeKEM.PPT.Frontier.LayerJoin
public import Proofs.BeeKEM.Security.SelectLevelsRegistrationSmall

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open Layers MeasureTheory IdealSecret SingleChallenge Batch.Path
open Lottery.Retry (mean)
open Registration (active)
open Oracle.RandomBits (clipped_pos clipped_le)

namespace Records

abbrev Criteria (m q r : Nat → Nat) :=
  ∀ z, Nat → Fin (Phase.Private.count r z) → Wide.Slot (q z) → Transcript (User (m z)) → Prop

def Matches (G : Layers.Plans m q (Varying.height q) L r) (C : Criteria m q r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i x,
    available (Varying.height q z) k ((G z k).groups a i) x ↔ C z k a i x

variable {G : Layers.Plans m q (Varying.height q) L r} {C : Criteria m q r}

noncomputable def loss (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (C : Criteria m q r) : Residual.Amount :=
  fun z k ↦ mean fun a ↦
    ∑ i, diff (Groups.publicMiss (Varying.positive q z) (S.K z) (S.e z) (f z)
      k (X z a) i (S.S z) (C z k a i))

theorem comparison (p : Inputs S W m q r) (hk : HKR S W)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ z a tags, Game.QueryBound (X z a tags) (q z + 1))
    (ok : Matches G C) :
    Residual.Close (Family.cut q (fun z k ↦ mean fun a : Fin (Phase.Private.count r z) ↦
      ∑ i, diff (((screened G z k).groups a i).missedRate (Varying.positive q z)
        (S.K z) (S.e z) (f z) k (X z a) i (S.S z))))
      (Family.cut q (loss S f X C)) := by
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  refine ((low.add low).mul_poly (pq.add (PolyBound.const 1))).mono fun z k pos ↦ ?_
  apply mean_bound (Phase.Private.positive r z)
  intro a i
  have iff := ok z (clipped q z k) (clipped_pos q z pos) (clipped_le q z k) a i
  apply Groups.publicMiss_bound _ _ _ _ _ _ _ _ _ _ (lim z a) (Nat.lt_succ_self _)
  exact fun _ _ _ _ ↦ (screen_iff _ _ _ _ _).trans (iff _)

theorem combine {a b c : Residual.Amount} (ab : Residual.Close a b)
    (bc : Residual.Close b c) : Residual.Close a c := by
  unfold Residual.Close at *
  refine (ab.add bc).mono fun z k _ ↦ ?_
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ (b z k) _)

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
