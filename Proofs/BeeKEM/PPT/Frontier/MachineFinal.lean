module

public import Proofs.BeeKEM.PPT.Frontier.MachineEqual
public import Proofs.BeeKEM.PPT.Frontier.MachineMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Phase.Private Phase.Private.Window

namespace Machine

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {M n i z : Nat} {A : Type} {enc : A ↪ Word}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {h : Nat → Nat} {hh : ∀ z, 0 < h z}

theorem all_raw_iff (S : Setup P bits) (W : Wire P) (q r : Nat → Nat)
    (hh : ∀ z, 0 < h z) (hm : ComputableInPolyTime m encUnary encUnary) :
    (∀ a : Program, RawSecure hh S (raw a (channel S W m) r) q) ↔
    (∀ {τ : Nat → Type} (D : Phase.Private.Original P bits m τ r),
      RawClient (channel S W m) q D → RawSecure hh S D q) := by
  constructor
  · intro all τ D ok
    obtain ⟨a,eq⟩ := represents_raw (fun _ ↦ rfl) ok
    exact (raw_congr hh S eq).mp (all a)
  exact fun all a ↦ all _ (raw_client hm (fun _ ↦ rfl) a q r)

theorem all_flex_iff (S : Setup P bits) (W : Wire P) (q r : Nat → Nat)
    (hh : ∀ z, 0 < h z) (hm : ComputableInPolyTime m encUnary encUnary) :
    (∀ a : Program, FlexSecure hh S (tagged a (channel S W m) W q r)) ↔
    (∀ {τ : Nat → Type} (T : Phase.Private.Tagged P bits m q τ r),
      FlexClient (channel S W m) W T → FlexSecure hh S T) := by
  constructor
  · intro all τ T ok
    obtain ⟨a,eq⟩ := represents_flex (fun _ ↦ rfl) ok
    exact (flex_congr hh S eq).mp (all a)
  exact fun all a ↦ all _ (tagged_client hm (fun _ ↦ rfl) a W q r)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

include b hk se ph room small

theorem flex_test (a : Program) :
    ∃ f : Tally.Reader, Tally.Efficient f ∧
      Tally.Represents S W (tagged a (channel S W m) W q r) f ∧
      (FlexSecure hh S (tagged a (channel S W m) W q r) ↔ UniformSmall
        (Residual.magnitude (Levels.Family.cut q (Tally.gap S W (Tally.coins S m q r) f)))) := by
  have ok := tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r
  obtain ⟨f,fast,eq⟩ := ok.pair_reader b
  exact ⟨f,fast,eq,ok.pair_iff b hk se ph room small eq⟩

include out

theorem raw_secure (a : Program) :
    RawSecure hh S (raw a (channel S W m) r) q :=
  (raw_client p.size.members (fun _ ↦ rfl) a q r).secure b hk se out ph room small

theorem flex_of_root (a : Program) :
    FlexSecure hh S (tagged a (channel S W m) W q r) :=
  (tagged_client p.size.members (fun _ ↦ rfl) a W q r).secure_of_root b hk se out ph room small

omit small in

theorem raw_checked (correct : Negligible S.error)
    {check : RoundCheck} (time : RoundCheckTime check) (ok : RoundCheckCorrect S W check)
    (a : Program) : RawSecure hh S (raw a (channel S W m) r) q :=
  raw_secure b hk se out ph room (honest p hk correct time ok) a

end Machine

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
