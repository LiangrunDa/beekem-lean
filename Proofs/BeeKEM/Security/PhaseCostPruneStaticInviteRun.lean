module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticInviteField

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

def plan (m q : Nat) : Online m q (m+2) :=
  Feature.encode 2
    (Fin.cases (fun _ ↦ true) fun a b ↦ decide (some b ≠ some a))
    (Fin.cases (fun _ _ ↦ true) fun _ _ c ↦ decide (c = 1))

theorem plain (t : Transcript (User m)) :
    ((plan m q).planWith (field m q).cut).selected 0 t = ⟨fun _ ↦ true,fun _ ↦ true⟩ := by
  refine congrArg₂ Mask.mk rfl ?_
  funext s
  simp only [Online.planWith, plan, Feature.cut, Feature.encode_row, Fin.cases_zero]

theorem selected {t : Transcript (User m)} {p more : Nat}
    (ok : InOrder t.log p more) (seq : Serial 1 t.log)
    (room : Broadcast.CommonRound.edge p more ≤ q+1) (a : User m) :
    ((plan m q).planWith (field m q).cut).selected a.succ t =
      (Broadcast.CommonRound.menu a p more q).mask 0 := by
  refine congrArg₂ Mask.mk ?_ ?_
  · simp only [Online.planWith, plan, Feature.encode, Fin.cases_succ]
  funext s
  simp only [Online.planWith, plan, Feature.cut, Feature.encode_row, Fin.cases_succ]
  exact row ok seq room s a

def Success (k q : Nat) (y : Transcript (User m)) : Prop :=
  ∃ i, ValidMask (Common.all m) k y
    (((plan m q).planWith (field m q).cut).selected i y)

theorem transfer {A : Setup P n m} {y : Transcript (User m)}
    (room : Traffic.Bands.Mirror.Example.budget A.batch ≤ q)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (world : Nat → Bool) (x : Ω) (tape : Nat → Bits n)
    (hit : Captures lo hi 0 k []
      ((D.derived f).game.run (A.run.player (q+1)) k world (x,tape)) y)
    (seq : Serial 1 y.log) (win : Game.Accept k true y) : Success k q y := by
  rw [show A.run.player (q+1) = A.player from
    Traffic.Bands.Mirror.Example.Meter.player _ _ (Nat.succ_le_succ room)] at hit
  unfold Traffic.Bands.Mirror.Example.Meter.Setup.player at hit
  rw [executed] at hit
  cases d : Traffic.Bands.Mirror.Example.Meter.route A.decide (D.initial x) <;> rw [d] at hit
  · refine ⟨0,?_⟩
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
  refine ⟨C.first.succ,?_⟩
  rw [selected (captured_order hit real) seq cap]
  apply hit.valid.mpr
  apply Phase.cover.of_valid
  exact (range_of_reached
    (tr := (D.derived f).game.run (branch C true vote) k world (x,tape)) real).valid
      cap log (hit.score.mp win).1

theorem covered {A : Setup P n m} (room : Traffic.Bands.Mirror.Example.budget A.batch ≤ q)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    {d : Nat} (J : Partition (q+1) d) (u : Seed n d (q+1)) (bit : Bool)
    (ω : Coins Ω (Bits n)) :
    let t := Public.visible
      ((D.derived f).game.run (Phase.stage J k u (A.run.player (q+1))) k (fun _ ↦ bit) ω)
    Game.Accept k true t → Success k q t := by
  intro t win
  let j := (ticket n d (q+1) u).1
  let p := truncate ((J.ord j).trans (J.le j)) (ticket n d (q+1) u).2
  have hit := game_capture D f (A.run.player (q+1)) k p bit (J.ord j) ω
  exact transfer room D f k _ _ _ (y := t) hit
    (Pack.serial_derived D f (Phase.stage J k u (A.run.player (q+1))) k (fun _ ↦ bit) ω) win

variable {P : Nat → Suite} {bits m q h N : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

def fields (bits m q N : Nat → Nat) : Fields bits m q N (fun _ ↦ 2) :=
  fun z _ _ ↦ field (m z) (q z)

theorem full (B : Announced P bits m q)
    (room : ∀ z tags, Traffic.Bands.Mirror.Example.budget (B z tags).value.batch ≤ q z) :
    Full J hh K e f (Actor.tagged (flexCode B)) (fields bits m q N) (fun z ↦ m z+2) := by
  intro z k _ u
  refine ⟨plan (m z) (q z),?_⟩
  rintro _ ⟨win,draw,bit,rfl⟩
  obtain ⟨i,good⟩ := covered (room z (Derived.tags draw.1))
    (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) k (J z) u bit draw win
  exact ⟨i,of_valid good⟩

end Invitations

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
