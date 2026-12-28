module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleSecure
public import Proofs.BeeKEM.Security.CommonPackFeatureRenewCover
public import Proofs.BeeKEM.Security.PhaseCostPruneShardUnaryMain
public import Proofs.BeeKEM.Security.PhaseRenewBranchPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select Wide.Select.Common Batch.Path
open SingleChallenge
open Pack (Feature Online throughRow)
open HeldOut (Trace)
open Phase.Auto (Cuts)
open Cost (Tick)
open Pack.Feature.Recovery (feature)
open Wide.Select.Meter (Actor)

variable {m q k B lo hi : Nat} {x y : Trace m}
    {xs ys : List (Query (User m))}

def grade (t : Trace m) : Fin (m+1) :=
  ⟨min (addCount t.log) m,by omega⟩

def rule (m q : Nat) : Shard.Rule m q (m+1) (Pack.Feature.Recovery.width m q) :=
  ⟨Nat.succ_pos _,feature m q,grade⟩

theorem grade_eq (cap : Captures lo hi 0 k [] x y) :
    grade (Public.visible y) = grade x := by
  change grade y = _
  apply Fin.ext
  simp only [grade,cap.2.1]
  rw [← window,Roster.adds_window]

theorem count_eq (u : User m) (edit : List.Forall₂ Weakens xs ys) (n : Option Nat) :
    xs.foldl (Feature.Recovery.advance u) n = ys.foldl (Feature.Recovery.advance u) n := by
  induction edit generalizing n with
  | nil => rfl
  | cons head _ ih =>
    cases head with
    | same => exact ih _
    | hide => exact ih n

private theorem read (i : Wide.Slot q) (xs : List (Query (User m))) :
    (feature m q).get i xs = match Polar.Stagger.author xs.getLast? with
      | some u => Feature.Recovery.encode u q xs.dropLast
      | none => 0 := by
  simp only [feature]
  cases xs.getLast? with
  | none => rfl
  | some z => cases z <;> rfl

theorem field_eq (edit : List.Forall₂ Weakens xs ys) (i : Wide.Slot q) :
    (feature m q).cut i xs = (feature m q).cut i ys := by
  have h := Polar.Stagger.through (i := i) edit
  rw [Feature.cut,Feature.cut,read,read,Polar.Stagger.last h]
  cases Polar.Stagger.author (throughRow i ys).getLast? with
  | none => rfl
  | some u =>
    simp only [Feature.Recovery.encode,Feature.Recovery.counter,Feature.Recovery.since,
      count_eq u (Polar.Stagger.tail h)]

theorem preserve {D : Online m q B} {j : Fin B}
    (cap : Captures lo hi 0 k [] x y)
    (good : Between (feature m q) k D j x) : Between (feature m q) k D j (Public.visible y) := by
  have edit : List.Forall₂ Weakens x.log y.log := by
    rw [cap.2.1]
    exact window_weakens lo hi _
  have eq : ((D.planWith (feature m q).cut).selected j (Public.visible y)) =
      ((D.planWith (feature m q).cut).selected j x) := by
    refine congrArg₂ Mask.mk rfl ?_
    funext i
    exact congrArg (D.read j i) (field_eq edit i).symm
  have now := Common.least_valid_iff_wallet.mpr (good.wallet.down good.initial good.row)
  have future := cap.valid.mpr (Phase.cover.of_valid lo hi now)
  obtain ⟨a,b⟩ := Common.least_minimal future.2.1 future.1
  constructor
  · rw [eq]
    exact fun u on ↦ good.initial u (a u on)
  · rw [eq]
    exact fun i on ↦ good.row i (b i on)
  rw [eq]
  exact (Phase.outsideWallet_iff edit _ _).mp good.wallet

theorem through {pool after : Set (Trace m)}
    (ready : Shard.Buckets (rule m q) k B pool)
    (kept : ∀ t ∈ after, ∃ x ∈ pool, ∃ lo hi y,
      Captures lo hi 0 k [] x y ∧ t = Public.visible y) :
    Shard.Buckets (rule m q) k B after := by
  intro a
  obtain ⟨D,ok⟩ := ready a
  refine ⟨D,?_⟩
  rintro t ⟨inside,same⟩
  obtain ⟨x,hx,_,_,y,cap,rfl⟩ := kept _ inside
  obtain ⟨j,good⟩ := ok x ⟨hx,(grade_eq cap).symm.trans same⟩
  exact ⟨j,preserve cap good⟩

abbrev Menu (m B : Nat) := Fin (m+1) → Fin B → Renew.Policy m

def Meets (R : Menu m B) (q k : Nat) (x : Trace m) : Prop :=
  ∃ a, Between (feature m q) k (Feature.Recovery.witness q (R (grade x))) a x

theorem Meets.of_valid {R : Menu m B} {a : Fin B}
    (len : x.log.length ≤ q+1)
    (ok : ValidMask (Common.all m) k x (((Renew.program (R (grade x) a) q).planWith
      throughRow).selected 0 x)) : Meets R q k x := by
  refine ⟨a,Prune.of_valid ?_⟩
  change ValidMask (Common.all m) k x
    (((Feature.Recovery.witness q (R (grade x))).planWith (feature m q).cut).selected a x)
  rw [Feature.Recovery.witness_eq _ _ _ len]
  exact ok

theorem Meets.of_trace {R : Menu m B} {a : Fin B}
    (len : x.log.length ≤ q+1) (serial : Pack.Serial 1 x.log)
    (real : Timing.Actual x.dag x.log) (safe : BeePred x.dag k x.log)
    (ok : Renew.Trace (R (grade x) a) x.dag x.log) : Meets R q k x :=
  .of_valid (a := a) len (ok.valid serial real safe)

theorem buckets {pool : Set (Trace m)} (R : Menu m B) (ok : ∀ x ∈ pool, Meets R q k x) :
    Shard.Buckets (rule m q) k B pool := by
  intro i
  refine ⟨Feature.Recovery.witness q (R i),?_⟩
  rintro t ⟨inside,rfl⟩
  exact ok _ inside

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
