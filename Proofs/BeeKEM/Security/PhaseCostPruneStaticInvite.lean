module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticThree
public import Proofs.BeeKEM.Security.CommonPackTake

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

namespace Broadcasts

open Wide.Select.Meter (Actor)
open Growing.RepeatedRecovery
open Pack.Syntax (BatchCase)
open Traffic.Bands.Mirror.Example
open Traffic.Bands.Mirror.Example.Meter (Setup Direct Announced rawCode flexCode)

namespace Invitations

open Live.Growing
open Broadcast.CommonRound
open Pack (throughRow Serial issued)

variable {U : Type} {P : Suite} {a b : U} {p e r m q : Nat} {xs : List U} {w : Watch}

def Added (ys : List (Query U)) (e : Nat) : Prop :=
  ∃ u x, Query.add u x e ∈ ys

theorem append {ys zs : List (Query U)} :
    Added (ys ++ zs) e ↔ Added ys e ∨ Added zs e := by
  simp only [Added,List.mem_append,exists_or]

theorem warm (u : U) (watch : Watch) (d : Nat) :
    ¬ Added (warmLog u watch d) e := by
  induction d with
  | zero => simp [warmLog,Added]
  | succ d ih =>
    rw [warmLog,append,append]
    split <;> simp [ih,show ¬ Added [Query.update u (d+1)] e by simp [Added]]
    all_goals simp [Added]

theorem invited (u x : U) (d : Nat) (ys : List U) :
    Added (addedLog u x d ys) e ↔ e = d := by
  simp [Added,addedLog,deliveries]

theorem setup :
    Added (RepeatedRecovery.setupLog a b p w xs) e ↔
      e = p+2 ∨ p+4 ≤ e ∧ e ≤ p+3+xs.length := by
  induction xs with
  | nil =>
    rw [RepeatedRecovery.setupLog,baseLog,append,append,invited]
    have stop : ¬ Added (sentLog a (p+3) [b]) e := by simp [Added,sentLog,deliveries]
    simp only [List.length_nil,warm,stop,false_or,or_false]
    omega
  | cons u ys ih =>
    rw [RepeatedRecovery.setupLog,append,ih,invited,List.length_cons,RepeatedRecovery.target]
    omega

variable [DecidableEq U]

theorem all_log (z : Public.Group U P) :
    Added (Broadcast.log a b xs p r w z) e ↔
      e = p+2 ∨ p+4 ≤ e ∧ e ≤ p+3+xs.length := by
  have turns0 (start : Nat) (ys : List U) : ¬ Added (Broadcast.moveLog r start ys) e := by
    induction ys generalizing start with
    | nil => simp [Broadcast.moveLog,Added]
    | cons u ys ih =>
      rw [Broadcast.moveLog,append,or_iff_left (ih _)]
      rintro ⟨v,x,mem⟩
      obtain ⟨_,_,bad⟩ := turns_only u start _ mem
      contradiction
  have records0 (c : U → Nat) (d : Nat) (ys : List U) :
      ¬ Added (Broadcast.records c d ys) e := by
    simp [Added,Broadcast.records,receipt]
  have relay0 (c : U → Nat) (ys : List U) (rows : List (U × Nat)) :
      ¬ Added (Broadcast.relayLog ys c rows) e := by
    simp [Added,Broadcast.relayLog,deliveries]
  have end0 (ys : List U) : ¬ Added (Broadcast.exposeLog z ys) e := by
    simp [Added,Broadcast.exposeLog]
  simp only [Broadcast.log,Broadcast.sessionLog,append,records0,relay0,turns0,end0,or_false,
    setup]

omit [DecidableEq U] in
theorem from_window {ys zs : List (Query U)} (same : List.Forall₂ Weakens ys zs) :
    Added ys e ↔ Added zs e :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ by
    induction same with
    | nil => rfl
    | cons rel _ ih => cases rel <;> simp [ih]

def InOrder (ys : List (Query (User m))) (p more : Nat) :=
  ∀ e, Added ys e ↔ e = p+2 ∨ p+4 ≤ e ∧ e ≤ p+3+more

theorem captured_order {x y : Transcript (User m)} {lo hi k : Nat}
    {u v : User m} {us : List (User m)}
    (hit : Captures lo hi 0 k [] x y)
    (run : Broadcast.Reached P u v us p r w x.dag x.log) :
    InOrder y.log p us.length := by
  obtain ⟨z,shape,_⟩ := run.shape
  intro i
  rw [hit.2.1, ← from_window (windowFrom_weakens ..), shape, all_log]

theorem InOrder.through {ys : List (Query (User m))} {more : Nat}
    (ok : InOrder ys p more) (serial : Serial 1 ys) (s : Wide.Slot q) :
    Added (throughRow s ys) e ↔
      (e = p+2 ∨ p+4 ≤ e ∧ e ≤ p+3+more) ∧ e ≤ s.val+1 := by
  rw [← ok e]
  constructor
  · rintro ⟨u,v,mem⟩
    have h : Added ys e := ⟨u,v,(Pack.through_prefix s ys).subset mem⟩
    have pos : 0 < e := by have := (ok e).mp h; omega
    exact ⟨h,((serial.through_iff (r := .add u v e) pos).mp mem).2⟩
  · rintro ⟨h,le⟩
    have pos : 0 < e := by have := (ok e).mp h; omega
    obtain ⟨u,v,mem⟩ := h
    exact ⟨u,v,(serial.through_iff (r := .add u v e) pos).mpr ⟨mem,le⟩⟩

end Invitations

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
