module

public import Proofs.BeeKEM.Security.SelectLevelsFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {G : Plans m q L} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {len : ∀ z, (P z).SK → Nat} {d : Target.Selectors m q}

section Programs

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (fh : Batch.NikePrograms P (FlexCoins P bits m q h) → Prop)
    (fe : Batch.SePrograms P (FlexCoins P bits m q h) → Prop)
    (rh : Batch.NikePrograms P (RawCoins P bits m q h) → Prop)
    (re : Batch.SePrograms P (RawCoins P bits m q h) → Prop)
    (ro : RootTests P bits m q h → Prop)

def FlexPlans : Prop :=
  ∀ (d : Target.Selectors m q) {σ : Nat → Type}
    (T : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0)), FlexFast T → Target.FlexBefore d T →
    ∃ (L : Nat → Nat) (G : Plans m q L), PolyBound L ∧ FlexCover G hh S d T ∧
      fh (flexKeys G hh S d T) ∧ fe (flexCipher G hh S d T)

def RawPlans : Prop :=
  ∀ (d : Target.Selectors m q) {σ : Nat → Type}
    (A : Phase.Private.Original P bits m σ (fun _ ↦ 0)), RawFast q A → Target.RawBefore d A →
    ∃ (L : Nat → Nat) (G : Plans m q L), PolyBound L ∧ RawCover G hh S d A ∧
      rh (rawKeys G hh S d A) ∧ re (rawCipher G hh S d A) ∧ ro (rawOutput G hh S d A)

end Programs

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (fixed : ∀ z x y, len z x = len z y)

include pm pq ph room fixed

section Flex

variable {fh : Batch.NikePrograms P (FlexCoins P bits m q h) → Prop}
    {fe : Batch.SePrograms P (FlexCoins P bits m q h) → Prop}
    (hk : Averaging.Secure (flexGames S m q h len).nikeGame
      (fun a ↦ fh a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (flexGames S m q h len).encryptionGame
      (fun a ↦ fe a ∧ Batch.CPA.Admissible len a))

include hk se

theorem flex_small {T : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0)}
    (before : Target.FlexBefore d T) (pl : PolyBound L) (cov : FlexCover G hh S d T)
    (allowH : fh (flexKeys G hh S d T)) (allowE : fe (flexCipher G hh S d T)) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨legalH,legalE⟩ := flex_admissible G hh S d T len (sizes_poly pm pq ph) fixed
  have keys : UniformSmall (magnitude fun z k ↦
      diff ((flexKeys G hh S d T z k).prob ((flexGames S m q h len).nikeGame z))) :=
    hk _ ⟨allowH, legalH⟩
  have cipher : UniformSmall (magnitude fun z k ↦
      diff ((flexCipher G hh S d T z k).prob ((flexGames S m q h len).encryptionGame z))) :=
    se _ ⟨allowE, legalE⟩
  rw [Phase.Private.flex_eq]
  refine scale_small (loss_poly pl pq ph d) (add_small keys cipher) ?_
  intro z k hk'
  rw [totalFlex, one_tape, Residual.flexTotal,
    flex_target (A := flexPlayer T 0 z) (G z k) (Actor.tagged_limit (fix T 0) z) (room z)
      (S.fill z) (S.pad z)
      (S.consistent z) (d z) (before z 0) (S.enc z) (S.decode z) (S.parse z)
      (S.independent z) (S.uniformKey z) (cov z k hk'), Groups.flex_average]
  simp only [loss, Nat.cast_mul, Nat.cast_ofNat]
  rfl

theorem flex_test (plans : FlexPlans hh S fh fe) : Target.FlexTest hh S m q := by
  intro d σ T fast before
  obtain ⟨_, _, pl, cov, left, right⟩ := plans d T fast before
  exact flex_small pm pq ph room fixed hk se before pl cov left right

theorem flex_all (pb : PolyBound bits) (small : Negligible S.honestError)
    (plans : FlexPlans hh S fh fe) : FlexAll hh S m q :=
  (Target.flex_all pm pb pq ph (fun z ↦ (room z).le) small).mpr
    (flex_test pm pq ph room fixed hk se plans)

end Flex

section Raw

variable {rh : Batch.NikePrograms P (RawCoins P bits m q h) → Prop}
    {re : Batch.SePrograms P (RawCoins P bits m q h) → Prop}
    {ro : RootTests P bits m q h → Prop}
    (hk : Averaging.Secure (rawGames S m q h len).nikeGame
      (fun a ↦ rh a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (rawGames S m q h len).encryptionGame
      (fun a ↦ re a ∧ Batch.CPA.Admissible len a))
    (out : Averaging.Secure (rootGame S m q h) ro)

include hk se out

theorem raw_small {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}
    (before : Target.RawBefore d A) (pl : PolyBound L) (cov : RawCover G hh S d A)
    (allowH : rh (rawKeys G hh S d A)) (allowE : re (rawCipher G hh S d A))
    (allowO : ro (rawOutput G hh S d A)) : UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨legalH,legalE⟩ := raw_admissible G hh S d A len (sizes_poly pm pq ph) fixed
  have keys : UniformSmall (magnitude fun z k ↦
      diff ((rawKeys G hh S d A z k).prob ((rawGames S m q h len).nikeGame z))) :=
    hk _ ⟨allowH, legalH⟩
  have cipher : UniformSmall (magnitude fun z k ↦
      diff ((rawCipher G hh S d A z k).prob ((rawGames S m q h len).encryptionGame z))) :=
    se _ ⟨allowE, legalE⟩
  have output : UniformSmall (magnitude fun z k ↦
      diff ((rawOutput G hh S d A z k).prob (rootGame S m q h z))) := out _ allowO
  rw [Phase.Private.raw_eq]
  refine scale_small (loss_poly pl pq ph d) (add_small (add_small keys cipher) output) ?_
  intro z k hk'
  rw [totalRaw, one_tape, Residual.rawTotal,
    raw_target (A := rawPlayer q A 0 z) (S.fill z) (S.pad z) (S.consistent z) (S.independent z)
      (G z k) (d z)
      (Actor.originals_limit q (fix A 0) z) (room z) (before z 0) (cov z k hk'),
    Groups.raw_average]
  simp only [loss, Nat.cast_mul, Nat.cast_ofNat]
  rfl

theorem raw_test (plans : RawPlans hh S rh re ro) : Target.RawTest hh S m q := by
  intro d σ A fast before
  obtain ⟨_, _, pl, cov, left, right, final⟩ := plans d A fast before
  exact raw_small pm pq ph room fixed hk se out before pl cov left right final

theorem raw_all (pb : PolyBound bits) (small : Negligible S.honestError)
    (plans : RawPlans hh S rh re ro) : RawAll hh S m q :=
  (Target.raw_all pm pb pq ph (fun z ↦ (room z).le) small).mpr
    (raw_test pm pq ph room fixed hk se out plans)

end Raw

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
