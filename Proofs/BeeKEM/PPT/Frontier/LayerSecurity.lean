module

public import Proofs.BeeKEM.PPT.Frontier.LayerUniform
public import Proofs.BeeKEM.PPT.Frontier.LayerAdmitted
public import Proofs.BeeKEM.Security.SelectLevelsInterior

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
open Oracle.RandomBits (clipped_pos clipped_le)
variable {G : Layers.Plans m q (Varying.height q) L r}

namespace Layers

section
variable {D : Suite} {n M Q h w : Nat} [MeasurableSpace D.PK] [MeasurableSpace D.SK]
    [MeasurableSpace D.DK] [MeasurableSpace D.Coins]

def Settled (Y : Groups M Q w) (hh : 0 < h) (K : Keys D) (e : D.SK ↪ Bits n)
    (f : Transform (Draw D M Q h) n) (k : Nat) (A : Derived.Tagged D n M Q)
    (i : Wide.Slot Q) (U : Sources D Unit) : Prop :=
  Y.Covers hh K e f k A i U ∨
    ∀ᵐ x ∂draws U M Q h, ∀ y, let t := Groups.transcript hh K e f k A x y
      Screen.Accept k i.val t →
        (Y.profile (Y.part i t)).Admitted hh k t (HeaderLog.equalities (table x))

theorem Settled.zero {Y : Groups M Q w} {hh : 0 < h} {K : Keys D} {e : D.SK ↪ Bits n}
    {f : Transform (Draw D M Q h) n} {k : Nat} {A : Derived.Tagged D n M Q}
    {i : Wide.Slot Q} {U : Sources D Unit} (ok : Settled Y hh K e f k A i U)
    (limit : ∀ tags, Game.QueryBound (A tags) (Q+1)) (room : Nat.clog 2 (Q+2) < h) :
    diff (Y.missedRate hh K e f k A i U) = 0 := by
  have zero : ∀ b, Y.missedRate hh K e f k A i U b = 0 := by
    rcases ok with cover | adm
    · exact cover.no_omission limit room
    · exact Groups.no_omission_of_admitted limit room adm
  rw [diff, zero, zero, sub_zero]
end

def Resolves (G : Layers.Plans m q (Varying.height q) L r) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (A : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z)) :
    Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i,
    Settled ((G z k).groups a i) (Varying.positive q z) (S.K z) (S.e z) (f z) k (A z a) i (S.S z)

end Layers

include b hk se

theorem FlexClient.layer_balance (client : FlexClient (channel S W m) W T)
    (u : Printed G) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Levels.Family.cut q (flexOmit G (Varying.positive q) S T)) :=
  (flex_body b u client).close p hk se (bounded u.rows)

theorem FlexClient.layer_iff (client : FlexClient (channel S W m) W T) (u : Printed G) :
    UniformSmall (flexKI S (Varying.positive q) T) ↔
      UniformSmall (magnitude (Levels.Family.cut q (flexOmit G (Varying.positive q) S T))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (client.layer_balance b hk se u).iff_small

include ph room small in
theorem FlexClient.secure_of_layers (client : FlexClient (channel S W m) W T) (u : Printed G)
    (ok : Resolves G S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun z a ↦ flexPlayer T a.val z)) :
    FlexSecure hh S T := by
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  apply (client.layer_iff b hk se u).mpr
  apply PPT.uniform_of_zero
  intro z k pos
  simp only [Levels.Family.cut, flexOmit, mean]
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  have done := ok z (clipped q z k) (clipped_pos q z pos) (clipped_le q z k) a i
  exact done.zero (Actor.tagged_limit (Phase.Private.fix T a.val) z) (Nat.lt_succ_self _)

include out

theorem RawClient.layer_balance (client : RawClient (channel S W m) q D)
    (u : Printed G) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Levels.Family.cut q (rawOmit G (Varying.positive q) S D)) :=
  (raw_body b u client).close p hk se out (bounded u.rows)

theorem RawClient.layer_iff (client : RawClient (channel S W m) q D) (u : Printed G) :
    UniformSmall (rawKI S (Varying.positive q) D q) ↔
      UniformSmall (magnitude (Levels.Family.cut q (rawOmit G (Varying.positive q) S D))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (client.layer_balance b hk se out u).iff_small

include ph room small in
theorem RawClient.secure_of_layers (client : RawClient (channel S W m) q D) (u : Printed G)
    (ok : Resolves G S (fun _ ↦ Data.unchanged) (fun z a _ ↦ rawPlayer q D a.val z)) :
    RawSecure hh S D q := by
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  apply (client.layer_iff b hk se out u).mpr
  apply PPT.uniform_of_zero
  intro z k pos
  simp only [Levels.Family.cut, rawOmit, mean]
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  have done := ok z (clipped q z k) (clipped_pos q z pos) (clipped_le q z k) a i
  exact done.zero (fun _ ↦ Actor.originals_limit q (Phase.Private.fix D a.val) z) (Nat.lt_succ_self _)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
