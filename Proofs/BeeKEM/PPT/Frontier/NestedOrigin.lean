module

public import Proofs.BeeKEM.PPT.Frontier.NestedCombined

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

def Printed (e : Nat) (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) (r : Nat → Nat)
    (X : Training.Panel.Players P bits m q) : Prop :=
  ∀ (z k : Nat), 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (Phase.Private.count r z)) ω,
    let t := Joint.run k (protocol S hh m q z) (f z) (X k j.val z) ω false
    Game.Accept k true t → Each (q z) k e (d z) t

theorem filtered (e : Nat) (d : Nat → Nat) (lim : ∀ a j z ids, Game.QueryBound (X a j z ids) (q z+1)) :
    Printed e d hh S f r (filter (scan m q d e) X) := by
  intro z k _ hi j ω t hit
  let u := Joint.run k (protocol S hh m q z) (f z) (X k j.val z) ω false
  have bound := joint_bound (protocol S hh m q z) (f z) (X k j.val z) k ω false (lim k j.val z)
  have re : Replayed u := Replayed.derived _ _ _ _ _ _ _
  let F := EndClient.test m q (scan m q d e) z k
  have eq : t = EndFilter.accept F u := by
    unfold t
    rw [filtered_run,show clipped q z k = k from min_eq_left hi]
  rw [eq] at hit ⊢
  have pass := ((scored_filter k u F rfl).mp hit).2
  have unchanged : EndFilter.accept F u = u := by
    rw [EndFilter.accept,show Public.visible u = u from rfl, pass,Bool.and_true]
  rw [unchanged]
  exact (scan_iff d e z k u re bound).mp pass

theorem Printed.mixed {Y : Training.Panel.Players P bits m q}
    (ok : Printed e d hh S f r X)
    (agree : ∀ k z (j : Fin (Phase.Private.count r z)) (v : Fin (Phase.Private.count (Single.coins bits q) z)),
      Y k (Extra.join r (Single.coins bits q) z (j,v)).val z =
        fun ids ↦ Phase.stage (Single.schedule (q z)) k (Single.code bits q z v) (X k j.val z ids)) :
    Mixed e d hh S f (focusWidth bits q r) Y := by
  intro z k pos hi a ω b t hit
  obtain ⟨⟨j,v⟩,rfl⟩ := (Extra.join r (Single.coins bits q) z).surjective a
  have one : challengeCount t.log ≤ 1 := by
    apply Focus.count hh S f Y k _ z ω b
    rw [agree k z j v]
    exact fun _ ↦ Single.once _ (Single.tiny _) _ _ _
  let G := protocol S hh m q z
  let J := Single.schedule (q z)
  let seed := Single.code bits q z v
  let A := X k j.val z
  let i := (Phase.ticket _ _ _ seed).1
  let p := Phase.truncate ((J.ord i).trans (J.le i)) (Phase.ticket _ _ _ seed).2
  have cap := Phase.game_capture G (f z) (A (Derived.tags ω.1)) k p b (J.ord i) ω
  let w := Phase.switch (Phase.boundary (J.left i) (J.right i) b)
  let u := Phase.attach p ω
  obtain ⟨y,eq⟩ := Residual.realized G (f z) (fun x ↦ A (Derived.tags x)) k u.1 u.2 w
  have rel : Public.visible ((G.derived (f z)).game.run (A (Derived.tags ω.1)) k w u) =
      Joint.run k G (f z) A (ω.1,y) false := eq
  have origin := ok z k pos hi j (ω.1,y)
  unfold t at hit one ⊢
  rw [agree k z j v] at hit one ⊢
  rw [← rel] at origin
  exact (origin (cap.score.mp hit)).move cap.1
    (cap.2.1.symm ▸ Phase.window_weakens (J.left i) (J.right i) _) one

end Pieces

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
