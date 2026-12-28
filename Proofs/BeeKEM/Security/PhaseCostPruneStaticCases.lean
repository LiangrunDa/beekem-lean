module

public import Proofs.BeeKEM.Security.PhaseCostPruneStatic
public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorConcrete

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

variable {P : Suite} {n m k q L : Nat} {Ω : Type}

def masks (q : Nat) (p : Fin L → BatchCase.Key m) : Fin (L+1) → Mask m q :=
  Fin.cases ⟨fun _ ↦ true, fun _ ↦ true⟩ (fun i ↦ BatchCase.mask q (p i))

theorem covered {p : Fin L → BatchCase.Key m} {A : Setup P n m}
    (assigned : ∃ i, p i = A.batch.code) (room : Traffic.Bands.Mirror.Example.budget A.batch ≤ q)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat) :
    Covers (masks q p) D f k (A.run.player (q+1)) := by
  intro world ω
  obtain ⟨x,y⟩ := ω
  rw [show A.run.player (q+1) = A.player from
    Traffic.Bands.Mirror.Example.Meter.player _ _ (Nat.succ_le_succ room)]
  unfold Traffic.Bands.Mirror.Example.Meter.Setup.player
  dsimp only
  rw [executed]
  cases h : Traffic.Bands.Mirror.Example.Meter.route A.decide (D.initial x)
  · intro _
    let vote := Traffic.Bands.Mirror.Example.Meter.judge A.decide false
    have good := (whole_run D f k world x y vote).1
    exact ⟨0,fun _ _ ↦ rfl,fun _ _ ↦ ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,
      fun _ _ leak ↦ (good.unexposed _ _ leak).elim⟩
  · intro win
    obtain ⟨i,spot⟩ := assigned
    refine ⟨i.succ,?_⟩
    have eq : masks q p i.succ = BatchCase.mask q A.batch.code := by
      rw [masks,Fin.cases_succ,spot]
    rw [eq]
    let C := A.batch
    let vote := Traffic.Bands.Mirror.Example.Meter.judge A.decide true
    have log := Timing.actual_derived D k (x,y) world (branch C true vote) f
    have hit := Broadcast.derived D f k C.early C.turns C.watch C.distinct world (x,y) vote
    have sz : C.capacity ≤ q := (le_max_left _ _).trans room
    exact (Broadcast.CommonRound.range_of_reached
      (tr := (D.derived f).game.run (branch C true vote) k world (x,y)) hit).valid
      ((Broadcast.CommonRound.capacity _ _ C.turns).trans (Nat.succ_le_succ sz)) log win.1

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

theorem raw_shared (A : Direct P bits m) (room : ∀ z, Traffic.Bands.Mirror.Example.budget (A z).batch ≤ q z) :
    Shared hh K e f (fun z _ ↦ Actor.originals q (rawCode A) z) (fun _ ↦ 2) :=
  fun z k _ ↦ ⟨masks (q z) (fun _ : Fin 1 ↦ (A z).batch.code),fun _ ↦
    covered (A := A z) ⟨0,rfl⟩ (room z) _ _ k⟩

def Known (B : Announced P bits m q) (r : Nat) : Prop :=
  ∀ z, ∃ p : Fin (r+1) → BatchCase.Key (m z), ∀ tags, ∃ i, p i = (B z tags).value.batch.code

theorem flex_shared {r : Nat} (B : Announced P bits m q) (ok : Known B r)
    (room : ∀ z tags, Traffic.Bands.Mirror.Example.budget (B z tags).value.batch ≤ q z) :
    Shared hh K e f (Actor.tagged (flexCode B)) (fun _ ↦ r+2) := by
  intro z k _
  obtain ⟨p,hit⟩ := ok z
  exact ⟨masks (q z) p, fun tags ↦
    covered (A := (B z tags).value) (hit tags) (room z tags) _ _ k⟩

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
