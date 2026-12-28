module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticInviteSecure
public import Proofs.BeeKEM.Security.PhaseCostPruneShardUnaryMain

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

variable {P : Suite} {n m k q lo hi : Nat} {Ω : Type}

def creator (t : Transcript (User m)) : User m :=
  match t.log with
  | .create u _ :: _ => u
  | _ => 0

def groupRule (m q : Nat) : Shard.Rule m q (m+1) 2 :=
  ⟨Nat.succ_pos _,field m q,creator⟩

def groupPlan (q : Nat) (u : User m) : Online m q 2 where
  initial i := (plan m q).initial (if i = 0 then 0 else u.succ)
  read i := (plan m q).read (if i = 0 then 0 else u.succ)

theorem lead {p d : Nat} {u v : User m} {us : List (User m)} {w : Watch}
    {x y : Transcript (User m)} (hit : Captures lo hi 0 k [] x y)
    (real : Broadcast.Reached P u v us p d w x.dag x.log) :
    creator y = u := by
  have first (l : Nat) : ∃ tail, warmLog u (observe p w) l = .create u 0 :: tail := by
    induction l with
    | zero => exact ⟨[],rfl⟩
    | succ l ih =>
      obtain ⟨_,eq⟩ := ih
      rw [warmLog,eq]
      exact ⟨_,rfl⟩
  have start (ls : List (User m)) :
      ∃ tail, RepeatedRecovery.setupLog u v p w ls = .create u 0 :: tail := by
    induction ls with
    | nil =>
      obtain ⟨_,eq⟩ := first (p+1)
      rw [RepeatedRecovery.setupLog,baseLog,eq]
      exact ⟨_,rfl⟩
    | cons a ls ih =>
      obtain ⟨_,eq⟩ := ih
      rw [RepeatedRecovery.setupLog,eq]
      exact ⟨_,rfl⟩
  obtain ⟨_,eq,_⟩ := real.shape
  obtain ⟨_,front⟩ := start us
  simp only [creator,hit.2.1,eq,Broadcast.log,Broadcast.sessionLog,front,List.cons_append,
    windowFrom_cons,windowEntry]

def Assigned (k q : Nat) (y : Transcript (User m)) : Prop :=
  ∃ i, ValidMask (Common.all m) k y
    (((groupPlan q (creator y)).planWith (field m q).cut).selected i y)

theorem assign {A : Setup P n m} {y : Transcript (User m)}
    (room : Traffic.Bands.Mirror.Example.budget A.batch ≤ q)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (world : Nat → Bool) (x : Ω) (tape : Nat → Bits n)
    (hit : Captures lo hi 0 k []
      ((D.derived f).game.run (A.run.player (q+1)) k world (x,tape)) y)
    (seq : Serial 1 y.log) (win : Game.Accept k true y) : Assigned k q y := by
  rw [show A.run.player (q+1) = A.player from
    Traffic.Bands.Mirror.Example.Meter.player _ _ (Nat.succ_le_succ room)] at hit
  unfold Traffic.Bands.Mirror.Example.Meter.Setup.player at hit
  rw [executed] at hit
  cases d : Traffic.Bands.Mirror.Example.Meter.route A.decide (D.initial x) <;> rw [d] at hit
  · refine ⟨0,?_⟩
    change ValidMask (Common.all m) k y
      (((plan m q).planWith (field m q).cut).selected 0 y)
    rw [plain]
    apply hit.valid.mpr
    apply Phase.cover.of_valid
    let vote := Traffic.Bands.Mirror.Example.Meter.judge A.decide false
    have good := (whole_run D f k world x tape vote).1
    exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,
      fun _ _ leak ↦ (good.unexposed _ _ leak).elim⟩
  let C := A.batch
  let vote := Traffic.Bands.Mirror.Example.Meter.judge A.decide true
  have log := Timing.actual_derived D k (x,tape) world (branch C true vote) f
  have real := Broadcast.derived D f k C.early C.turns C.watch C.distinct world (x,tape) vote
  have sz : C.capacity ≤ q := (le_max_left _ _).trans room
  have cap := (Broadcast.CommonRound.capacity _ _ C.turns).trans (Nat.succ_le_succ sz)
  refine ⟨1,?_⟩
  change ValidMask (Common.all m) k y
    (((plan m q).planWith (field m q).cut).selected (creator y).succ y)
  rw [lead hit real,selected (captured_order hit real) seq cap]
  apply hit.valid.mpr
  apply Phase.cover.of_valid
  exact (range_of_reached
    (tr := (D.derived f).game.run (branch C true vote) k world (x,tape)) real).valid
      cap log (hit.score.mp win).1

theorem staged {A : Setup P n m} (room : Traffic.Bands.Mirror.Example.budget A.batch ≤ q)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    {d : Nat} (J : Partition (q+1) d) (u : Seed n d (q+1)) (bit : Bool)
    (ω : Coins Ω (Bits n)) :
    let t := Public.visible
      ((D.derived f).game.run (Phase.stage J k u (A.run.player (q+1))) k (fun _ ↦ bit) ω)
    Game.Accept k true t → Assigned k q t := by
  intro t win
  let j := (ticket n d (q+1) u).1
  let p := truncate ((J.ord j).trans (J.le j)) (ticket n d (q+1) u).2
  have hit := game_capture D f (A.run.player (q+1)) k p bit (J.ord j) ω
  exact assign room D f k _ _ _ (y := t) hit
    (Pack.serial_derived D f (Phase.stage J k u (A.run.player (q+1))) k (fun _ ↦ bit) ω) win

theorem buckets {pool : Set (HeldOut.Trace m)}
    (each : ∀ x ∈ pool, Assigned k q x) :
    Shard.Buckets (groupRule m q) k 2 pool := by
  intro u
  refine ⟨groupPlan q u,?_⟩
  rintro t ⟨inside,rfl⟩
  obtain ⟨i,good⟩ := each t inside
  exact ⟨i,of_valid good⟩

end Invitations

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
