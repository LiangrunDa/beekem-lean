module

public import Proofs.BeeKEM.PPT.Frontier.RecordEstimate
public import Proofs.BeeKEM.PPT.Frontier.LayerFinal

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

open Layers Records MeasureTheory IdealSecret SingleChallenge Batch.Path
open Oracle.RandomBits (clipped_pos clipped_le)
open Lottery.Retry (mean)
variable {G : Layers.Plans m q (Varying.height q) L r} {C : Criteria m q r}

namespace Records

variable {f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z)}
    {X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z)}

def Covered (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (C : Criteria m q r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i,
    Groups.Check (Varying.positive q z) (S.K z) (S.e z) (f z) k (X z a) i (S.S z)
      (C z k a i)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in
theorem Covered.zero (ok : Covered S f X C) :
    ∀ z k, 1 ≤ k → Family.cut q (Records.loss S f X C) z k = 0 := by
  intro z k pos
  let j := clipped q z k
  simp only [Family.cut, Records.loss, mean]
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun i _ ↦ ?_))
  have clear := ok z j (clipped_pos q z pos) (clipped_le q z k) a i
  have zero (u : Bool) :
      Groups.publicMiss (Varying.positive q z) (S.K z) (S.e z) (f z) j (X z a)
        i (S.S z) (C z j a i) u = 0 := by
    let U := {x | ∀ y,
      let t := Groups.transcript (Varying.positive q z) (S.K z) (S.e z) (f z) j (X z a) x y
      Screen.Accept j i.val t → C z j a i t}
    have null : draws (S.S z) (m z) (q z) (Varying.height q z) Uᶜ = 0 := ae_iff.mp clear
    let μ := law (draws (S.S z) (m z) (q z) (Varying.height q z)) (uniform (bits z))
    have outside : μ (Uᶜ ×ˢ Set.univ) = 0 := by
      dsimp only [μ,law]
      rw [Measure.prod_prod, null, zero_mul]
    rw [Groups.publicMiss, measureReal_def]
    refine Eq.trans (congrArg ENNReal.toReal (measure_mono_null ?_ outside)) ENNReal.toReal_zero
    rintro ⟨x,y⟩ hit
    refine ⟨fun good ↦ ?_, Set.mem_univ _⟩
    obtain ⟨v,eq,_⟩ := Screen.simulate (fun _ ↦ true)
      (generate (m z) (q z) (Varying.height q z) (Varying.positive q z) (S.K z) (S.e z))
      (f z) j (X z a (Derived.tags x)) x (ReadTree.cut (FlexEnd.At.cut i u) y)
    have view : Groups.outcome (Varying.positive q z) (S.K z) (S.e z) (f z) j (X z a) i u (x,y) =
        Groups.transcript (Varying.positive q z) (S.K z) (S.e z) (f z) j (X z a) x v := eq
    exact hit.2 (view.symm ▸ good v (view ▸ hit.1))
  rw [diff, zero, zero, sub_zero]

end Records

include b hk se

theorem FlexClient.record_close (client : FlexClient (channel S W m) W T)
    (u : Printed G) (ok : Records.Matches G C) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) C)) := by
  refine Records.combine (client.layer_balance b hk se (autoPrint p u)) ?_
  exact comparison p hk (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (fun z a ↦ flexPlayer T a.val z) (fun z a ↦ Actor.tagged_limit (Phase.Private.fix T a.val) z) ok

theorem FlexClient.record_iff (client : FlexClient (channel S W m) W T)
    (u : Printed G) (ok : Records.Matches G C) :
    UniformSmall (flexKI S (Varying.positive q) T) ↔
      UniformSmall (magnitude (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) C))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (client.record_close b hk se u ok).iff_small

include ph room small in
theorem FlexClient.secure_of_records (client : FlexClient (channel S W m) W T) (u : Printed G)
    (ok : Records.Matches G C)
    (all : Records.Covered S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (fun z a ↦ flexPlayer T a.val z) C) : FlexSecure hh S T := by
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  exact (client.record_iff b hk se u ok).mpr (PPT.uniform_of_zero (all.zero))

include out

theorem RawClient.record_close (client : RawClient (channel S W m) q D)
    (u : Printed G) (ok : Records.Matches G C) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) C)) := by
  refine Records.combine (client.layer_balance b hk se out (autoPrint p u)) ?_
  exact comparison p hk (fun _ ↦ Data.unchanged)
    (fun z a _ ↦ rawPlayer q D a.val z) (fun z a _ ↦ Actor.originals_limit q (Phase.Private.fix D a.val) z) ok

theorem RawClient.record_iff (client : RawClient (channel S W m) q D)
    (u : Printed G) (ok : Records.Matches G C) :
    UniformSmall (rawKI S (Varying.positive q) D q) ↔
      UniformSmall (magnitude (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) C))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (client.record_close b hk se out u ok).iff_small

include ph room small in
theorem RawClient.secure_of_records (client : RawClient (channel S W m) q D) (u : Printed G)
    (ok : Records.Matches G C)
    (all : Records.Covered S (fun _ ↦ Data.unchanged)
      (fun z a _ ↦ rawPlayer q D a.val z) C) : RawSecure hh S D q := by
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  exact (client.record_iff b hk se out u ok).mpr (PPT.uniform_of_zero (all.zero))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
