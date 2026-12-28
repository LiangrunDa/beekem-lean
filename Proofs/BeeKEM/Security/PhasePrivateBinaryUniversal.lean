module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryVote

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Universal

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

variable (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

def plain (q : Nat → Nat) (b : Bool) (a : Nat) := raw b q (A a) a
def derived (b : Bool) (a : Nat) := flex b (T a) a

theorem plain_ready (pq : PolyBound q) (active : RawReady q A) (b : Bool) :
    RawReady q (plain A q b) := by
  change RawReady q (fun a ↦ original q b (Window.Last.plainOnly q (A a) a))
  apply original_ready
  obtain ⟨⟨p,pp,setup⟩,u,pu,fee⟩ := active
  have n := pq.add (PolyBound.const 1)
  have test := Agreement.Observe.protect_poly n (Cost.check_poly n n)
  refine ⟨⟨_,pp.add (PolyBound.const 1),fun a z i ↦ Nat.add_le_add_right (setup a z i) 1⟩,
    _,((pu.add pu).add test).add (PolyBound.const 7),?_⟩
  intro a z i
  exact (Agreement.Observe.Windows.Only.within _ (m z) a (q z+1)).code false (fee a z i)

theorem derived_ready (pq : PolyBound q) (active : FlexReady T) (b : Bool) :
    FlexReady (derived T b) := by
  change FlexReady (fun a ↦ tagged b (Window.Last.tagOnly (T a) a))
  apply tagged_ready
  obtain ⟨⟨p,pp,setup⟩,u,pu,fee⟩ := active
  have n := pq.add (PolyBound.const 1)
  have test := Agreement.Observe.protect_poly n (Cost.check_poly n n)
  refine ⟨⟨_,pp.add (PolyBound.const 1),fun a z i ↦ Nat.add_le_add_right (setup a z i) 1⟩,
    _,((pu.add pu).add test).add (PolyBound.const 7),?_⟩
  intro a z i tags
  refine ⟨?_,(Agreement.Observe.Windows.Only.within _ (m z) a (q z+1)).code false (fee a z i tags).2⟩
  have le := (fee a z i tags).1
  change ((T a z i).value tags).steps+1 ≤ u z+u z+_+7
  omega

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q r : Nat → Nat)

def RawWin : Prop :=
  ∀ {σ : Nat → Type} (A : Nat → Original P bits m σ r), RawReady q A →
    UniformSmall fun z k ↦ rawExcess S hh (A (clipped q z k)) q z k

def FlexWin : Prop :=
  ∀ {σ : Nat → Type} (T : Nat → Tagged P bits m q σ r), FlexReady T →
    UniformSmall fun z k ↦ flexExcess S hh (T (clipped q z k)) z k

def RawKI : Prop :=
  ∀ {σ : Nat → Type} (A : Nat → Original P bits m σ r), RawReady q A →
    UniformSmall fun z k ↦ rawKI S hh (A (clipped q z k)) q z k

def FlexKI : Prop :=
  ∀ {σ : Nat → Type} (T : Nat → Tagged P bits m q σ r), FlexReady T →
    UniformSmall fun z k ↦ flexKI S hh (T (clipped q z k)) z k

def PlainWin : Prop :=
  ∀ {σ : Nat → Type} (A : Original P bits m σ r), RawFast q A → UniformSmall (rawExcess S hh A q)

def TaggedWin : Prop :=
  ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T → UniformSmall (flexExcess S hh T)

def PlainKI : Prop :=
  ∀ {σ : Nat → Type} (A : Original P bits m σ r), RawFast q A → UniformSmall (rawKI S hh A q)

def TaggedKI : Prop :=
  ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T → UniformSmall (flexKI S hh T)

variable {hh S m q r}

theorem RawWin.constant (ok : RawWin hh S m q r) : PlainWin hh S m q r :=
  fun A cheap ↦ ok (fun _ ↦ A) (Book.raw_constant A cheap)

theorem FlexWin.constant (ok : FlexWin hh S m q r) : TaggedWin hh S m q r :=
  fun T cheap ↦ ok (fun _ ↦ T) (Book.flex_constant T cheap)

theorem RawKI.constant (ok : RawKI hh S m q r) : PlainKI hh S m q r :=
  fun A cheap ↦ ok (fun _ ↦ A) (Book.raw_constant A cheap)

theorem FlexKI.constant (ok : FlexKI hh S m q r) : TaggedKI hh S m q r :=
  fun T cheap ↦ ok (fun _ ↦ T) (Book.flex_constant T cheap)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem RawWin.ki (pq : PolyBound q) (ok : RawWin hh S m q r) : RawKI hh S m q r := by
  intro σ A active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have both := (ok _ (plain_ready A pq active true)).add (ok _ (plain_ready A pq active false))
  exact (both.add both).mono fun z k _ ↦ raw_votes S hh (A (clipped q z k)) q z k

theorem FlexWin.ki (pq : PolyBound q) (ok : FlexWin hh S m q r) : FlexKI hh S m q r := by
  intro σ T active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have both := (ok _ (derived_ready T pq active true)).add (ok _ (derived_ready T pq active false))
  exact (both.add both).mono fun z k _ ↦ flex_votes S hh (T (clipped q z k)) z k

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include pm pq ph room small

theorem RawKI.win (ok : RawKI hh S m q r) : RawWin hh S m q r := by
  intro σ A active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let err := fun z ↦ Wide.draws (S.S z) (m z) (q z) (h z) {x | ¬ S.Works m q h hh z x}
  have risk : UniformSmall (fun z _ ↦ err z) :=
    ⟨err,S.simultaneous hh pm pq ph room small,fun _ _ _ ↦ le_rfl⟩
  refine ((ok A active).add risk).mono fun z k _ ↦ ?_
  let B := A (clipped q z k)
  let D := (protocol S hh m q z).controller.source
  have meas := measurable D.game B z (fun a ↦ a.player (q z+1)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) false
  have result := Game.guarantee (G := rawGame S hh m q r z) (μ := distribution S m q h r z)
    (A := rawActor B q z) (bad := rawBad S hh B q z k) (ε := err z) meas le_rfl
  refine (result ?_).score.trans (add_le_add ENNReal.half_le_self le_rfl)
  intro w
  apply Private.bound
  intro x bad all
  let act := (Private.read B z x.1).value
  have good := (all x.2.2 k w (act.player (q z+1)) (act.queryBound _)).1
  simp only [rawGame,rawActor,run] at bad
  exact bad.elim (fun no ↦ no good.1) (fun e ↦ Bool.false_ne_true (good.2.symm.trans e))

theorem FlexKI.win (ok : FlexKI hh S m q r) : FlexWin hh S m q r := by
  intro σ T active
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let err := fun z ↦ Wide.draws (S.S z) (m z) (q z) (h z) {x | ¬ S.Works m q h hh z x}
  have risk : UniformSmall (fun z _ ↦ err z) :=
    ⟨err,S.simultaneous hh pm pq ph room small,fun _ _ _ ↦ le_rfl⟩
  refine ((ok T active).add risk).mono fun z k _ ↦ ?_
  let B := T (clipped q z k)
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  have meas := measurable D.game B z (fun a ↦ Tag.compile (Actor.select a)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) false
  have result := Game.guarantee (G := flexGame S hh m q r z) (μ := distribution S m q h r z)
    (A := flexActor B z) (bad := flexBad S hh B z k) (ε := err z) meas le_rfl
  refine (result ?_).score.trans (add_le_add ENNReal.half_le_self le_rfl)
  intro w
  apply Private.bound
  intro x bad all
  let act := (Private.read B z x.1).value
  let tag := Derived.tags x.2.1
  have good := (all x.2.2 k w (Actor.select act tag) (Actor.select_queries act tag)).2
    (Derived.transform (S.enc z) (S.decode z))
  simp only [flexGame,flexActor,run,Source.compiled_run] at bad
  exact bad.elim (fun no ↦ no good.1) (fun e ↦ Bool.false_ne_true (good.2.symm.trans e))

theorem raw_iff : RawKI hh S m q r ↔ RawWin hh S m q r :=
  ⟨RawKI.win pm pq ph room small,RawWin.ki pq⟩

theorem flex_iff : FlexKI hh S m q r ↔ FlexWin hh S m q r :=
  ⟨FlexKI.win pm pq ph room small,FlexWin.ki pq⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Universal
