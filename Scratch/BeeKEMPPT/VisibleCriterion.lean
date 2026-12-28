import Scratch.BeeKEMPPT.Research.b_definitions.VisibleClosure
import Proofs.BeeKEM.PPT.Frontier.HeightGuardMain

noncomputable section
namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.VisibleClosure

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Phase.Private Phase.Private.Window
open scoped ENNReal

def verdict : Test := fun x ↦ x.2.2

theorem verdict_time : Fast verdict :=
  (ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBool))).snd'.snd'

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z)

theorem raw_original (S : Setup P bits) (W : Wire P)
    (D : Phase.Private.Original P bits m σ r) (z k : ℕ) :
    gap (rawGame S hh m q r z) (distribution S m q h r z)
      (rawActor D q z) k (rawView S W hh D q z k) verdict = rawKI S hh D q z k := by
  refine gap_eq _ _ _ _ _ _ (B := rawActor D q z) ?_
  intro w x
  simp only [rawGame,rawActor,Phase.Private.run,rawView,verdict,observe_guess]

theorem flex_original (S : Setup P bits) (W : Wire P)
    (T : Phase.Private.Tagged P bits m q σ r) (z k : ℕ) :
    gap (flexGame S hh m q r z) (distribution S m q h r z)
      (flexActor T z) k (flexView S W hh T z k) verdict = flexKI S hh T z k := by
  refine gap_eq _ _ _ _ _ _ (B := flexActor T z) ?_
  intro w x
  simp only [flexGame,flexActor,Phase.Private.run,SingleChallenge.Source.compiled_run,
    flexView,verdict,observe_guess]

variable
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (p : Inputs S W m q r) (room : ∀ z, Nat.clog 2 (q z + 2) ≤ h z)
    (err : Negligible S.honestError)

include p room err

theorem raw_iff :
    (∀ a : Machine.Program, RawSecure hh S (Machine.raw a (channel S W m) r) q) ↔
      (∀ (a : Machine.Program) (f : Test), Fast f →
        let D := Machine.raw a (channel S W m) r
        UniformSmall (fun z k ↦ gap (rawGame S hh m q r z) (distribution S m q h r z)
          (rawActor D q z) k (rawView S W hh D q z k) f)) := by
  refine ⟨fun all a _ hf ↦ raw_program p hh all a hf,fun all a ↦ ?_⟩
  have ki := all a verdict verdict_time
  simp only [raw_original] at ki
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := HeightGuard.raw S hh (Machine.raw a (channel S W m) r)
    (bounded p.size.members) (bounded p.size.queries) room err
  exact ⟨ki,rel,Phase.Private.raw_score S hh _ ki rel⟩

theorem flex_iff :
    (∀ a : Machine.Program, FlexSecure hh S (Machine.tagged a (channel S W m) W q r)) ↔
      (∀ (a : Machine.Program) (f : Test), Fast f →
        let T := Machine.tagged a (channel S W m) W q r
        UniformSmall (fun z k ↦ gap (flexGame S hh m q r z) (distribution S m q h r z)
          (flexActor T z) k (flexView S W hh T z k) f)) := by
  refine ⟨fun all a _ hf ↦ flex_program p hh all a hf,fun all a ↦ ?_⟩
  have ki := all a verdict verdict_time
  simp only [flex_original] at ki
  exact (HeightGuard.iff_ki room err p).mpr ki

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.VisibleClosure
end
