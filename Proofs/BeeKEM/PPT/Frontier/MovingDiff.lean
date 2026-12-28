module

public import Proofs.BeeKEM.PPT.Frontier.MovingCover
public import Proofs.BeeKEM.PPT.Frontier.MovingTrials

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q L r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {G : Plans m q L r} {C : Records.Criteria m q r}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

noncomputable def slices (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Nat → Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (C : Records.Criteria m q r) : Residual.Amount :=
  fun z k ↦
    let j := clipped q z k
    mean fun a ↦ ∑ i : Wide.Slot (q z),
      (diff (Screen.slice (generate _ _ _ (Varying.positive q z) (S.K z) (S.e z))
        (f z) (fun x ↦ X z j a (Derived.tags x)) k (draws (S.S z) _ _ _) i.val) -
      diff (Groups.publicMiss (Varying.positive q z) (S.K z) (S.e z) (f z)
        k (X z j a) i (S.S z) (C z k a i)))

theorem comparison (p : Inputs S W m q r) (hk : HKR S W)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Nat → Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ z k a tags, Game.QueryBound (X z k a tags) (q z+1)) (ok : Sound G)
    (eq : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a i t,
      Levels.Replay.RealLog (q z) (Varying.positive q z) k t → Screen.Accept k i.val t →
        (C z k a i t ↔ (G z k a i).covered (Varying.positive q z) k i t)) :
    Residual.Close (Levels.Family.cut q (slices S f X C)) (Levels.Family.cut q (earned G S f X)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  refine ((low.add low).mul_poly (pq.add (PolyBound.const 1))).mono fun z k pos ↦ ?_
  apply Records.mean_bound (Phase.Private.positive r z)
  intro a i
  let j := clipped q z k
  have hp := clipped_pos q z pos
  have hc := clipped_le q z k
  obtain ⟨sound,unique⟩ := ok z j hp hc a i
  exact (G z j a i).axis_error (Varying.positive q z) j i (S.K z) (S.e z) (f z)
    (X z (clipped q z j) a) (S.S z) (lim z _ a) (Nat.lt_succ_self _) sound unique
    (C z j a i) (eq z j hp hc a i)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving
