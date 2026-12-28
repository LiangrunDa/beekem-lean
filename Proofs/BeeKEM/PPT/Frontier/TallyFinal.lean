module

public import Proofs.BeeKEM.PPT.Frontier.TallyAccount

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

open Oracle.RandomBits (clipped_pos clipped_le)

namespace Tally

noncomputable def scaled (m q : Nat → Nat) (X : Residual.Amount) : Residual.Amount :=
  fun z k ↦ (factor m q z : ℝ) * X z (clipped q z k)

theorem scale_iff (pm : PolyBound m) (pq : PolyBound q) (X : Residual.Amount) :
    UniformSmall (magnitude (scaled m q X)) ↔
      UniformSmall (magnitude (Family.cut q X)) := by
  constructor
  · intro small
    refine small.mono fun z k _ ↦ ?_
    apply ENNReal.ofReal_le_ofReal
    rw [scaled,abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (show (1 : ℝ) ≤ factor m q z by exact_mod_cast factor_pos m q z)
  intro small
  refine (small.mul_poly (factor_poly pm pq)).mono fun z k _ ↦ ?_
  simp only [magnitude,scaled,Family.cut,abs_mul,Nat.abs_cast,ENNReal.ofReal_mul
    (Nat.cast_nonneg _),ENNReal.ofReal_natCast,le_refl]

def Represents (S : Setup P bits) (W : Wire P)
    (T : Phase.Private.Tagged P bits m q σ r) (f : Reader) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 →
    (factor m q z : ℝ) * gap S W (coins S m q r) f z k =
      totalFlex (Varying.positive q) S T z k -
      totalFlex (Varying.positive q) S (independent S q T) z k

include b hk se small in
theorem close (client : FlexClient (channel S W m) W T) {f : Reader} (eq : Represents S W T f) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (scaled m q (gap S W (coins S m q r) f)) := by
  let p' : Inputs S W m q (Extra.width r (Training.width S m q)) :=
    ⟨{p.size with privateBits := unary_add' p.size.privateBits (Training.width_time p)},
      p.program,p.good,p.coin⟩
  let b' : Boxes p' := ⟨b.encrypt,b.time,b.ok⟩
  have safe := (independent_client p client).secure_of_public b' hk se
    (hh := Varying.positive q) (Varying.poly_height (bounded p.size.queries))
    (fun _ ↦ Nat.le_succ _) small (fun _ _ _ ↦ Copies.only _ _ _)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := safe.1
  rw [Phase.Private.flex_eq] at ki
  refine ki.mono fun z k pos ↦ ?_
  simp only [magnitude,scaled,eq z _ (clipped_pos q z pos) (clipped_le q z k)]
  rw [EndClient.flex_clip (Varying.positive q) S T z k,
    EndClient.flex_clip (Varying.positive q) S (independent S q T) z k,sub_sub_cancel]

end Tally

include b in
theorem FlexClient.pair_reader (client : FlexClient (channel S W m) W T) :
    ∃ f : Tally.Reader, Tally.Efficient f ∧ Tally.Represents S W T f :=
  Tally.account b client

include b hk se ph room small

theorem FlexClient.pair_iff (client : FlexClient (channel S W m) W T)
    {f : Tally.Reader} (eq : Tally.Represents S W T f) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (Family.cut q (Tally.gap S W (Tally.coins S m q r) f))) :=
  (Ranking.flex_at_iff ph room small p (Tally.close b hk se small client eq)).trans
    (Tally.scale_iff (bounded p.size.members) (bounded p.size.queries) _)

include out in

theorem FlexClient.secure_of_root (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T := by
  obtain ⟨f,fast,eq⟩ := client.pair_reader b
  obtain ⟨ε,tiny,le⟩ := Tally.small_of_root p out (Tally.coins_time p) f fast
  exact (client.pair_iff b hk se ph room small eq).mpr
    ⟨_,tiny,fun z k pos ↦ ENNReal.ofReal_le_ofReal
      (le z _ (clipped_pos q z pos) (clipped_le q z k))⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
