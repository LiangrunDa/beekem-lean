module

public import Proofs.BeeKEM.Security.PhaseLearningColorAny
public import Proofs.BeeKEM.Security.PhaseLearningPruneLogic
public import Proofs.BeeKEM.Security.PhaseLearningColorSpread

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

variable {m q k n B W : Nat} {F : Feature m q W} {P : Palette m q B}
    {pool : Set (Trace m)} {D : Online m q B} {x : Trace m} {i : Fin B}

def ruleAt (D : Online m q B) (i : Fin B) : Site m q → Bool
  | .inl u => D.initial i u
  | .inr (s,xs) => D.read i s xs

theorem between_iff_fit : Between F k D i x ↔ (limits F k x).Fits (ruleAt D i) := by
  let M := ((D.planWith F.cut).selected i x)
  have lower (c : Coord m q) :
      value M c = ruleAt D i ((limits F k x).atSite c) := by cases c <;> rfl
  constructor
  · intro ok c
    refine ⟨?_,fun hit ↦ Labeling.wallet_iff_permitted.mp ok.wallet c ((lower c).trans hit)⟩
    cases c with
    | inl a => exact ok.initial a
    | inr s => exact ok.row s
  intro fit
  refine ⟨fun a ↦ (fit (.inl a)).1,fun s ↦ (fit (.inr s)).1,?_⟩
  exact Labeling.wallet_iff_permitted.mpr fun c hit ↦
    (fit c).2 ((lower c).symm.trans hit)

theorem between_rule_iff {rules : Fin B → Site m q → Bool} :
    Between F k (Labeling.realize rules) i x ↔ (limits F k x).Fits (rules i) := by
  rw [between_iff_fit]
  have eq : ruleAt (Labeling.realize rules) i = rules i := by
    funext s
    rcases s with a | ⟨j,xs⟩ <;> rfl
  rw [eq]

theorem feasible_rules :
    Feasible F k B pool ↔ ∃ rules : Fin B → Site m q → Bool,
      ∀ v ∈ pool, ∃ j, (limits F k v).Fits (rules j) := by
  constructor
  · rintro ⟨T,valid⟩
    exact ⟨ruleAt T,fun v hv ↦ (valid v hv).imp fun _ ↦ between_iff_fit.mp⟩
  rintro ⟨rules,valid⟩
  exact ⟨Labeling.realize rules,fun v hv ↦ (valid v hv).imp fun _ ↦ between_rule_iff.mpr⟩

def Points (F : Feature m q W) (P : Palette m q B) (k : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ v ∈ pool, P.Fits (limits F k v)

theorem Points.feasible (ok : Points F P k pool) : Feasible F k B pool :=
  feasible_rules.mpr ⟨P.label,fun v hv ↦ ⟨_,ok v hv⟩⟩

theorem Points.direct (ok : Points F P k pool) (v : Trace m) (inside : v ∈ Greedy.allowed pool) :
    Between F k (Labeling.realize P.label) (P.group (limits F k v)) v :=
  inside.elim (fun h ↦ between_rule_iff.mpr (ok v h)) blank

def points (F : Feature m q W) (P : Palette m q B) (pos : 0 < B) :
    BatchFit.Plan m q B W :=
  ⟨pos,F,fun t _ v i ↦ P.group (limits F t (v i))⟩

theorem Points.pairs (ok : Points F P k pool) (pos : 0 < B)
    {Y : Fin n → Trace m} (inside : ∀ a, Y a ∈ Greedy.allowed pool) :
    (F.data Y ((points F P pos).label k n Y) (Common.all m)).WalletPairs k :=
  pairs_of_between (D := Labeling.realize P.label) fun a ↦ ok.direct _ (inside a)

theorem Points.serves (ok : Points F P k pool) (pos : 0 < B)
    {Y : Fin n → Trace m} (inside : ∀ a, Y a ∈ Greedy.allowed pool) (i : Fin n) :
    let c := (points F P pos).label k n Y
    Between F k (F.data Y c (Common.all m)).unionTable (c i) (Y i) :=
  union_between (ok.pairs pos inside) i

theorem Points.guarded (ok : Points F P k pool) (pos : 0 < B)
    {Y : Fin n → Trace m} (inside : ∀ a, Y a ∈ Greedy.allowed pool)
    (i : Fin n) (actual : Replayed (Y i)) :
    let c := (points F P pos).label k n Y
    ValidMask (Common.all m) k (Y i) (Traffic.Guard.guarded
      (F.data Y c (Common.all m)).unionTable F (c i) (Y i)) :=
  guarded_union (ok.pairs pos inside) i actual

theorem feasible_signals_iff {d : Nat} {watch : Fin d → Coord m q}
    (listen : (Joint.cohort F pool).Attentive k watch) :
    Feasible F k (2 ^ d) pool ↔ ∀ v ∈ pool, Possible q k v := by
  refine ⟨fun yes _ hv ↦ individual yes hv,fun sound ↦ feasible_iff.mpr ?_⟩
  let key := Labeling.fingerprint (Common.all m) watch
  exact ⟨fun v ↦ key v.1, wallet_iff.mp (listen.pairs (Joint.individual_iff.mpr sound))⟩

theorem points_iff :
    Points F P k pool ↔ ∀ v ∈ pool, P.check (limits F k v) = true :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ (P.check_iff _).symm

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
