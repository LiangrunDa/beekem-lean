module

public import Proofs.BeeKEM.Security.PhaseTrafficLongRuns

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

open Learning.BatchFit.Prune
open Phase.Auto (Cuts)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {B : Derived.Actors P bits m q}

def Runs (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (B : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d x y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := (D.derived (f z)).game.run (B z (Derived.tags x)) k (switch d) (x,y)
    Game.Accept k true t → Clear (q z) t

theorem Scope.runs (ok : Scope hh K e f B) : Runs hh K e f B :=
  fun z k hk d x y ↦ ok z k hk (Derived.tags x) (switch d) (x,y)

theorem of_schedule (ok : ∀ z k, 1 ≤ k → ∀ d x y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := (D.derived (f z)).game.run (B z (Derived.tags x)) k (switch d) (x,y)
    Game.Accept k true t → Ordered k t) :
    Runs hh K e f B := by
  intro z k pos d x y D t win
  obtain ⟨policy,prior⟩ := ok z k pos d x y win
  exact policy.clear (entries_derived D k (x,y) (switch d) _ _) win.1 prior

theorem Runs.full (ok : Runs hh K e f B) :
    Shard.Full J hh K e f B (rules bits m q N) 0 := by
  intro z k pos u
  apply buckets
  rintro _ ⟨win,⟨x,y⟩,bit,rfl⟩
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let A := B z (Derived.tags x)
  let a := Phase.stage (J z) k u A
  let ticket0 := ticket (bits z) (N z) (q z+1) u
  let j := ticket0.1
  let p := truncate (((J z).ord j).trans ((J z).le j)) ticket0.2
  have cap := game_capture D (f z) A k p bit ((J z).ord j) (x,y)
  have clear := ok z k pos _ x _ (cap.score.mp win)
  refine ⟨(real_log_derived D k (x,y) (fun _ ↦ bit) a (f z)).time,
    Pack.serial_derived D (f z) a k (fun _ ↦ bit) (x,y),?_⟩
  exact clear.window cap (real_log_derived D k _ _ A (f z)).time
    (Pack.serial_derived D (f z) A k _ _)

section Never

variable {L W : Nat → Nat} {R : Shard.Rules bits m q N L W}

theorem without (ok : ∀ z tags, Wide.NeverCompromise (B z tags)) :
    Shard.Full J hh K e f B R 0 :=
  fun z k pos u ↦ Shard.buckets_of_feasible
    ((every (K := K) (e := e) (f := f) (hh := hh) ok).full
      (J := J) (F := Shard.fields R) z k pos u)

end Never

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
