module

public import Proofs.BeeKEM.Security.SelectLevelsShareClose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}
variable {G : Grouping m q} {u : Spot.Test m q} {F : Spot.Score m}

variable {x : Amount} {game : PublicEvent m → Amount}

def Conclusion (W : Law m) (d : Target.Selectors m q) (G : Grouping m q)
    (F : Spot.Score m) (x : Amount) (game : PublicEvent m → Amount) (R : Nat → Nat) :=
  Growing R ∧ UniformSmall (agreement W d (tail W d R)) ∧
    WindowSmall q (total W d (top W d R) G F) ∧
    Residual.Close x (fun z k ↦ game (tail W d R) z (clipped q z k))

theorem conclude (ok : Controlled W d (fun _ _ _ ↦ True) G F)
    (balance : SlowClose q x (fun R ↦ game (tail W d R))) :
    ∃ R, Conclusion W d G F x game R := by
  obtain ⟨U,first,small⟩ := ok.slow
  obtain ⟨V,second,close⟩ := balance
  have rise := growing_min first second
  exact ⟨_,rise,pair_negligible W d rise,small _ rise (fun _ ↦ min_le_left ..),
    close _ rise (fun _ ↦ min_le_right ..)⟩

theorem Conclusion.iff (ok : Conclusion W d G F x game R) :
    UniformSmall (magnitude x) ↔ WindowSmall q (game (tail W d R)) :=
  ok.2.2.2.iff_small.trans (window_iff ..)

end Share

open Registration
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

variable (G : Grouping m q)

section
variable (T : FlexCase P bits m q)

theorem flex_owner_result (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (flexOwnerTests pm pq (Spot.always m q) G hh S T j)) :
    ∃ R, Share.Conclusion (flexLaw hh S T) T.d G (flexScore hh S T)
      (totalFlex hh S T.player) (flexPair hh S T) R :=
  Share.conclude (flex_controlled pm pq room ok _ G T
    (Spot.reads_all T.d) sparse tests)
    (flex_owner_close pm pq room ok G T sparse tests)

theorem flex_owner_player (secure : WithRegistration S q reveal (flexOwnerTests pm pq (Spot.always m q) G hh S T))
    (all : ∀ p : PublicEvent m, (∀ z k t, p z k t → Attention.eligible T.d z k t) →
      UniformSmall (Share.agreement (flexLaw hh S T) T.d p) → WindowSmall q (flexPair hh S T p)) :
    UniformSmall (flexKI S hh T.player) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  obtain ⟨R,done⟩ := flex_owner_result pm pq room ok G T sparse (Checks.of_core core)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact done.iff.mpr (all _ (Share.diffuse_tail _ _ done.1).1 done.2.1)

end

section
variable (A : RawCase P bits m q)

theorem raw_owner_result (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (rawOwnerTests pm pq (Spot.always m q) G hh S A j))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (ownerRoot pm pq (Spot.always m q) G hh S A j)) :
    ∃ R, Share.Conclusion (rawLaw hh S A) A.d G (rawScore hh S A)
      (totalRaw m q h hh S A.player) (rawPair hh S A) R :=
  Share.conclude (raw_controlled pm pq room ok _ G A
    (Spot.reads_all A.d) sparse tests extra)
    (raw_owner_close pm pq room ok G A sparse tests extra)

theorem raw_owner_player (secure : WithRegistration S q reveal (rawOwnerTests pm pq (Spot.always m q) G hh S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (ownerRoot pm pq (Spot.always m q) G hh S A j))
    (all : ∀ p : PublicEvent m, (∀ z k t, p z k t → Attention.eligible A.d z k t) →
      UniformSmall (Share.agreement (rawLaw hh S A) A.d p) → WindowSmall q (rawPair hh S A p)) :
    UniformSmall (rawKI S hh A.player q) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  obtain ⟨R,done⟩ := raw_owner_result pm pq room ok G A sparse (Checks.of_core core) extra
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact done.iff.mpr (all _ (Share.diffuse_tail _ _ done.1).1 done.2.1)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
