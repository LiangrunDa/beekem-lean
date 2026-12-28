module

public import Proofs.BeeKEM.Security.PhaseTrafficLongSparse
public import Proofs.BeeKEM.Security.PhaseTrafficFrontierUsers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

namespace Sparse

open Learning.BatchFit.Prune
open Pack.Labeling
open Learning.Joint.Meter.Color
open Cost (Tick ViewBound)
open Frontier (users)

open Phase.Auto (Cuts)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {B : Derived.Actors P bits m q}

variable {r : Nat}

def rules (bits m q N : Nat → Nat) (r : Nat) :
    Shard.Rules bits m q N (fun z ↦ size (m z) (q z) r) (fun z ↦ m z+2) :=
  fun z _ _ ↦ rule (m z) (q z) r

def programs (bits m q N : Nat → Nat) (r : Nat) : Shard.Meter.Programs (rules bits m q N r) :=
  fun z _ _ ↦ ⟨code (m z) (q z) r,2⟩

theorem ready (bits m q N : Nat → Nat) (r : Nat) (pm : PolyBound m) (pq : PolyBound q) :
    Shard.Meter.Ready (programs bits m q N r) := by
  have cost := ((PolyBound.const 5).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 7)
  refine ⟨_,(price_poly pm pq r).add cost,?_⟩
  intro z _ _ _
  exact ⟨(show 2 ≤ 7 by decide).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)),
    fun i xs len views ↦ (Feature.author_within _ _ i xs len views).trans (Nat.le_add_left _ _),
    fun _ len views ↦ (ID.run_steps r (step _ _) (fun j ↦ step_steps j len views)).trans (Nat.le_add_right _ _)⟩

def Runs (r : Nat) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (B : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d x y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := (D.derived (f z)).game.run (B z (Derived.tags x)) k (switch d) (x,y)
    Game.Accept k true t → Clear (q z) t ∧ (users t.log).card ≤ r

theorem of_limit (run : LongWindow.Runs hh K e f B)
    (bound : ∀ z tags, Frontier.Bounded r (B z tags)) :
    Runs r hh K e f B := by
  intro z k hk d x y D t win
  refine ⟨run z k hk d x y win,?_⟩
  let G := (D.derived (f z)).game
  let st := G.init k (x,y)
  have count := (bound z (Derived.tags x) st.2).execute G k (x,y) (switch d) 0 st.1
  rwa [Finset.empty_union] at count

theorem same_users {m lo hi k : Nat} {s t : Transcript (User m)}
    (hit : Captures lo hi 0 k [] s t) : users t.log = users s.log := by
  unfold users
  rw [hit.2.1]
  change ((Scan.leaks (window lo hi s.log)).map Prod.fst).toFinset = _
  rw [Phase.leaks (window_weakens lo hi s.log)]

theorem Runs.full (ok : Runs r hh K e f B) :
    Shard.Full J hh K e f B (rules bits m q N r) 0 := by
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
  obtain ⟨clear,small⟩ := ok z k pos _ x _ (cap.score.mp win)
  refine ⟨(real_log_derived D k (x,y) (fun _ ↦ bit) a (f z)).time,
    Pack.serial_derived D (f z) a k (fun _ ↦ bit) (x,y),?_,?_⟩
  · exact clear.window cap (real_log_derived D k _ _ A (f z)).time
      (Pack.serial_derived D (f z) A k _ _)
  · exact (congrArg Finset.card (same_users cap)).trans_le small

end Sparse

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
