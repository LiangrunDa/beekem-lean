module

public import Proofs.BeeKEM.Security.SelectLevelsQuantilePrior

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

variable {C : Fin W → Seed m q h}

def Adjustable (C : Fin W → Seed m q h) (B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∃ a, ∃ w : Weight, w.base = 1 ∧ Dense (sample (w.seed (C a))) B k R i t

def Balanced (C : Fin W → Seed m q h) (B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  0 < W ∧ Dense (prior C) B k R i t

theorem Affordable.mono {B' : Nat} (ok : Affordable c B k R i t) (le : B ≤ B') :
    Affordable c B' k R i t := by
  obtain ⟨M,T,good,small,fit,paid⟩ := ok
  exact ⟨M,T,good,small,fit,paid.trans le⟩

theorem Balanced.mono {B' : Nat} (ok : Balanced C B k R i t) (le : B ≤ B') :
    Balanced C B' k R i t :=
  ⟨ok.1,ok.2.trans (Nat.mul_le_mul_right _ le)⟩

theorem Balanced.adjustable (ok : Balanced C B k R i t) :
    Adjustable C B k R i t := by
  obtain ⟨a,j,dense⟩ := prior_component ok.1 ok.2
  exact ⟨a,bias j.val,rfl,dense⟩

theorem balanced_of_bill (hh : 0 < h) (ok : ∃ a, Affordable (C a) B k R i t) :
    Balanced C (premium m q W B) k R i t := by
  obtain ⟨a,pay⟩ := ok
  exact ⟨Nat.zero_lt_of_lt a.isLt,prior_dense hh ⟨a,pay⟩⟩

theorem Adjustable.zero (ok : Adjustable C B k 0 i t) (run : Replay.RealLog q hh k t) :
    ∃ a, Affordable (C a) (B^32) k 0 i t := by
  obtain ⟨a,w,base,dense⟩ := ok
  exact ⟨a,(Quantile.dense_zero run base dense).2⟩

theorem Adjustable.edits {L J : Nat} {A : CoveringArray.Table (Coord m q) L}
    {Y : Fin J → Replay.Nearby.Colors q h}
    (ok : Adjustable C B k R i t) (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (mask : Biased.Covers d R A) (paint : Replay.Nearby.Covers R Y)
    (enough : q-1 ≤ d*R) :
    ∃ a, Affordable (C a) ((B*(L*J))^32) k R i t := by
  obtain ⟨a,w,base,dense⟩ := ok
  exact ⟨a,(Quantile.dense_edits run hit base mask paint enough dense).2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
