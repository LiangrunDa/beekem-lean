module

public import Proofs.BeeKEM.PPT.Frontier.RepeatEstimate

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

open Records.Digits
variable {d : Nat → Nat}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z)}
    {X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z)}

namespace Records.Digits

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem cheap_of_size (lim : ∀ z a tags, Game.QueryBound (X z a tags) (q z + 1))
    (cost : ∀ z, 2 ^ ((q z - 1) * length (Varying.height q z)) ≤ d z) : Cheap S f X d := by
  intro z k _ _ a i x y _ _ ok _
  exact (price_le (Varying.positive q z) k i _ ((lim z a (Derived.tags x)).length
    ((generate _ _ _ (Varying.positive q z) (S.K z) (S.e z)).derived (f z)).game k
    (fun _ ↦ false) (x,y)) ok).trans (cost z)

def BoundedRows (q : Nat → Nat) : Prop :=
  PolyBound (fun z ↦ 2 ^ ((q z - 1) * length (Varying.height q z)))

theorem BoundedRows.ready (ok : BoundedRows q) :
    ∃ d : Nat → Nat, (∀ z, 0 < d z) ∧ ComputableInPolyTime d encUnary encUnary ∧
      ∀ z, 2 ^ ((q z - 1) * length (Varying.height q z)) ≤ d z := by
  let value := fun z ↦ 2 ^ ((q z - 1) * length (Varying.height q z))
  obtain ⟨e,t,large⟩ := ok
  let b := (Finset.range t).sup value
  refine ⟨fun z ↦ FairRows.trialsBase e z + b,fun z ↦
    (FairRows.base_pos e z).trans_le (Nat.le_add_right _ _),
    unary_add' (FairRows.base_time e) (.const b),fun z ↦ ?_⟩
  by_cases g : t ≤ z
  · exact le_trans (large z g) ((Nat.pow_le_pow_left (Nat.le_succ z) e).trans
      (Nat.le_add_right _ _))
  exact le_trans (show value z ≤ b from Finset.le_sup
    (f := value) (Finset.mem_range.mpr (by omega))) (Nat.le_add_left _ _)

end Records.Digits

include b hk se

theorem FlexClient.repeat_close (client : FlexClient (channel S W m) W T)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary)
    (cheap : Cheap (q := q) (r := r) S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (fun z a ↦ flexPlayer T a.val z) d) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (full m q r))) := by
  let cat := randomCatalogue p (Sampler.tries d) (Sampler.tries_pos d pos) (FairRows.tries_time time)
  have a := (client.expand p (Digits.budget_time p.size time)).record_close
    (Digits.boxes b time) hk se cat.print cat.correct
  rw [Extra.flex_total] at a
  refine Records.combine a ?_
  exact estimate p hk pos (fun z a ↦ flexPlayer (Extra.expand (Budget m q d) T) a.val z)
    (fun z a ↦ Actor.tagged_limit (Phase.Private.fix T a.val) z)
    cheap (Extra.flex_play (Budget m q d) T)

include ph room small in
theorem FlexClient.repeat_iff (client : FlexClient (channel S W m) W T) (ok : BoundedRows q) :
    FlexSecure hh S T ↔
      UniformSmall (magnitude (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (full m q r)))) := by
  obtain ⟨d,pos,time,cost⟩ := ok.ready
  have a := client.repeat_close b hk se pos time
    (cheap_of_size (fun z a ↦ Actor.tagged_limit (Phase.Private.fix T a.val) z) cost)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← a.iff_small, ← Phase.Private.flex_eq]
  constructor
  · intro secure
    have ki := secure.1
    rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T] at ki
    exact ki
  exact flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small T

include out

theorem RawClient.repeat_close (client : RawClient (channel S W m) q D)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary)
    (cheap : Cheap (q := q) (r := r) S (fun _ ↦ Data.unchanged)
      (fun z a _ ↦ rawPlayer q D a.val z) d) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) (full m q r))) := by
  let cat := randomCatalogue p (Sampler.tries d) (Sampler.tries_pos d pos) (FairRows.tries_time time)
  have a := (client.expand p (Digits.budget_time p.size time)).record_close
    (Digits.boxes b time) hk se out cat.print cat.correct
  rw [Extra.raw_total] at a
  refine Records.combine a ?_
  exact estimate p hk pos (fun z a _ ↦ rawPlayer q (Extra.expand (Budget m q d) D) a.val z)
    (fun z a _ ↦ Actor.originals_limit q (Phase.Private.fix D a.val) z)
    cheap (fun z a v ↦ funext fun _ ↦ Extra.raw_play (Budget m q d) D q z a v)

include ph room small in
theorem RawClient.repeat_iff (client : RawClient (channel S W m) q D) (ok : BoundedRows q) :
    RawSecure hh S D q ↔
      UniformSmall (magnitude (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) (full m q r)))) := by
  obtain ⟨d,pos,time,cost⟩ := ok.ready
  have a := client.repeat_close b hk se out pos time
    (cheap_of_size (fun z a _ ↦ Actor.originals_limit q (Phase.Private.fix D a.val) z) cost)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← a.iff_small, ← Phase.Private.raw_eq]
  constructor
  · intro secure
    have ki := secure.1
    rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D] at ki
    exact ki
  exact raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small D

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
