module

public import Proofs.BeeKEM.PPT.Frontier.MachineFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Levels.Family Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)

include b hk se room

theorem FlexClient.ki_of_public (client : FlexClient (channel S W m) W T)
    (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1)) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T,
    Phase.Private.flex_eq]
  have gaps := ((client.simulate_view b (Inspect.single m q r) false).work b (.const 1)).gaps hk se
  refine (flex_covered (T := T) (S := S) (bounded p.size.members) (bounded p.size.queries)
    gaps.1 gaps.2).mono fun z k pos ↦ ?_
  simp only [magnitude, flex_equal (hh := Varying.positive q) S only z k pos, le_refl]

include out

theorem RawClient.ki_of_public (client : RawClient (channel S W m) q D)
    (only : ∀ z i, Redact.PublicOnly (fix D i z) (q z+1)) :
    UniformSmall (rawKI S hh D q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D,
    Phase.Private.raw_eq]
  have gaps := ((client.simulate_view b (Inspect.single m q r) false).work b (.const 1)).gaps
    hk se out
  refine (raw_covered (A := D) (S := S) (bounded p.size.members) (bounded p.size.queries)
    gaps.1 gaps.2.1 gaps.2.2).mono fun z k pos ↦ ?_
  simp only [magnitude, raw_equal (q := q) (hh := Varying.positive q) S only z k pos, le_refl]

theorem RawClient.ki (client : RawClient (channel S W m) q D) :
    UniformSmall (rawKI S hh D q) := by
  let p' : Inputs S W m q (Extra.width r (Training.width S m q)) :=
    ⟨{p.size with privateBits := unary_add' p.size.privateBits (Training.width_time p)},
      p.program,p.good,p.coin⟩
  let b' : Boxes p' := ⟨b.encrypt,b.time,b.ok⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D,
    Phase.Private.raw_eq, (Copies.close b out client).iff_small, ← Phase.Private.raw_eq]
  exact (Copies.independent_client p client).ki_of_public b' hk se out
    (fun _ ↦ Nat.le_succ _) (fun _ _ ↦ Copies.only _ _ _)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
