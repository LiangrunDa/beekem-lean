module

public import Proofs.BeeKEM.PPT.Frontier.NestedCheck
public import Proofs.BeeKEM.PPT.Frontier.NestedSplitBase
public import Proofs.BeeKEM.PPT.Frontier.NestedMove

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace Pieces

open Inspect Common.Pack
open Levels.Survives.Focus (atSlot keep)
variable {M Q : Nat} {A : Type} {enc : A ↪ Word}

open FairRows Levels
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {hh : ∀ z, 0 < h z} {e : Nat}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Training.Panel.Players P bits m q}

def Mixed (e : Nat) (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) (r : Nat → Nat)
    (X : Training.Panel.Players P bits m q) : Prop :=
  ∀ (z k : Nat), 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (Phase.Private.count r z)) ω b,
    let t := Joint.run k (protocol S hh m q z) (f z) (X k j.val z) ω b
    Game.Accept k true t → Good (q z) k e (d z) t

def filter (F : EndClient.Code) (X : Training.Panel.Players P bits m q) :
    Training.Panel.Players P bits m q :=
  fun a j z ids ↦ EndFilter.wrap (EndClient.test m q F z (clipped q z a)) (X a j z ids)

theorem filtered_run (F : EndClient.Code) (z k j : Nat)
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool) :
    Joint.run k (protocol S hh m q z) (f z) (filter F X k j z) ω b =
    EndFilter.accept (EndClient.test m q F z (clipped q z k))
      (Joint.run k (protocol S hh m q z) (f z) (X k j z) ω b) := by
  dsimp only [Joint.run,filter]
  rw [EndFilter.actual]
  rfl

theorem scored_filter {M : Nat} (k : Nat) (t : Transcript (User M))
    (F : EndFilter.Test (User M)) (vis : Public.visible t = t) :
    Game.Accept k true (EndFilter.accept F t) ↔ Game.Accept k true t ∧ (F t).value = true := by
  rw [EndFilter.scored_iff,vis]
  rfl

variable (lim : ∀ a j z ids, Game.QueryBound (X a j z ids) (q z+1))
include lim

theorem Mixed.remaining (ok : Mixed e d hh S f r X) :
    Scored d hh S f r (filter (skipMirror m q e) X) := by
  refine ⟨0,?_⟩
  intro z _ k pos cap j ω b t hit
  have clip : clipped q z k = k := min_eq_left cap
  let u := Joint.run k (protocol S hh m q z) (f z) (X k j.val z) ω b
  have bound := joint_bound (protocol S hh m q z) (f z) (X k j.val z) k ω b (lim k j.val z)
  have re : Replayed u := Replayed.derived _ _ _ _ _ _ _
  have eq : t = EndFilter.accept (EndClient.test m q (skipMirror m q e) z k) u := by
    unfold t
    rw [filtered_run,clip]
  rw [eq] at hit ⊢
  rw [scored_filter k u _ rfl, skipMirror_iff e z k u re bound] at hit
  exact (ok z k pos cap j ω b hit.1).resolve_left hit.2

theorem selected (e : Nat) :
    Tested e hh S f (filter (neg (skipMirror m q e)) X) := by
  intro k j z ω b _ t hit
  let u := Joint.run k (protocol S hh m q z) (f z) (X k j z) ω b
  have bound := joint_bound (protocol S hh m q z) (f z) (X k j z) k ω b (lim k j z)
  have re : Replayed u := Replayed.derived _ _ _ _ _ _ _
  have len : u.log.length ≤ q z+1 := (lim k j z (Derived.tags ω.1)).length _ _ _ _
  unfold t at hit ⊢
  rw [filtered_run] at hit ⊢
  rw [scored_filter k u _ rfl] at hit
  have pass : Bands.Mirror.Test e (q z) (clipped q z k) u := by
    by_contra no
    have keep := (skipMirror_iff e z _ u re bound).mpr no
    exact Bool.false_ne_true ((Bool.not_eq_true' _).mp hit.2 |>.symm.trans keep)
  exact pass.cap len

end Pieces

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
