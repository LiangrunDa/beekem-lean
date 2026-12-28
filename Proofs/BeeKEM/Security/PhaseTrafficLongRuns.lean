module

public import Proofs.BeeKEM.Security.PhaseTrafficLongSchedule
public import Proofs.BeeKEM.Security.PhaseCostPruneStatic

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

variable {P : Suite} {m q n k : Nat} {Ω : Type} {D : Data (User m) Ω P n}
    {f : Transform Ω n} {A : Wide.Player P n m}

def Ordered (k : Nat) (t : Transcript (User m)) : Prop :=
  Local t.dag t.log ∧ (Earlier t.dag t.log ∨ FewRotations k t.log ∨ t.log.length < k)

theorem ordered (q : Nat)
    (ok : ∀ w ω, let t := (D.derived f).game.run A k w ω
                 Game.Accept k true t → Ordered k t) :
    Supports q D f k A := by
  intro w ω t accept
  obtain ⟨step,enough⟩ := ok _ _ accept
  exact step.clear (entries_derived D k ω w A f) accept.1 enough

theorem long (limit : Game.QueryBound A (q+1)) (hk : q+2 ≤ k)
    (schedule : ∀ w ω, let t := (D.derived f).game.run A k w ω
                       Game.Accept k true t → Local t.dag t.log) :
    Supports q D f k A :=
  ordered _ fun w ω accept ↦
    ⟨schedule w ω accept,.inr (.inr (lt_of_le_of_lt (limit.length _ _ w ω) hk))⟩

theorem long_iff (limit : Game.QueryBound A (q+1)) (hk : q+2 ≤ k) :
    Supports q D f k A ↔
      ∀ w ω, let t := (D.derived f).game.run A k w ω
             Game.Accept k true t → Common.clear q (Common.all m) k t = true := by
  constructor
  · intro ok w ω t win
    exact (ok _ _ win).all (real_log_derived D k ω w A f).time (Pack.serial_derived D f A k w ω) k
  intro ok w ω t win
  exact of_big (real_log_derived D k ω w A f).time (Pack.serial_derived D f A k w ω)
    (by_budget (limit.length _ _ _ _) hk) (ok _ _ win)

theorem universal {X : Wide.Player P n m} (ok : Wide.NeverCompromise X)
    (q : Nat) (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat) :
    StaticMasks.Covers (fun _ : Fin 1 ↦ (⟨fun _ ↦ true,fun _ ↦ true⟩ : Mask m q)) D f k X :=
  fun w ω _ ↦ ⟨0,fun _ _ ↦ rfl,fun _ _ ↦ ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,
    fun u v leak ↦ (absence _ _ ω w ok u v leak).elim⟩

variable {P : Nat → Suite} {bits m q h N : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {B : Derived.Actors P bits m q}

def Scope (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (B : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ tags,
    Supports (q z) (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) k (B z tags)

theorem scope (ok : ∀ z k, 1 ≤ k → ∀ tags w ω,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := (D.derived (f z)).game.run (B z tags) k w ω
    Game.Accept k true t → Ordered k t) : Scope hh K e f B :=
  fun z k pos tags ↦ ordered _ (ok z k pos tags)

def rules (bits m q N : Nat → Nat) :
    Shard.Rules bits m q N (fun z ↦ size (m z) (q z)) (fun z ↦ m z+2) :=
  fun z _ _ ↦ rule (m z) (q z)

def programs (bits m q N : Nat → Nat) : Shard.Meter.Programs (rules bits m q N) :=
  fun z _ _ ↦ ⟨code (m z) (q z),2⟩

theorem ready (bits m q N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :
    Shard.Meter.Ready (programs bits m q N) := by
  have cost := ((PolyBound.const 5).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 7)
  refine ⟨_,(price_poly pm pq).add cost,?_⟩
  intro z _ _ _
  exact ⟨(show 2 ≤ 7 by decide).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)),
    fun i xs len views ↦ (Feature.author_within _ _ i xs len views).trans (Nat.le_add_left _ _),
    fun _ len views ↦ (number_steps len views).trans (Nat.le_add_right _ _)⟩

theorem Scope.full (ok : Scope hh K e f B) :
    Shard.Full J hh K e f B (rules bits m q N) 0 := by
  intro z k pos u
  apply buckets
  rintro _ ⟨win,draw,bit,rfl⟩
  exact staged (ok z k pos (Derived.tags draw.1)) (J z) u bit draw win

theorem every (ok : ∀ z tags, Wide.NeverCompromise (B z tags)) :
    StaticMasks.Shared hh K e f B (fun _ ↦ 2) := by
  intro z k _
  refine ⟨fun _ ↦ ⟨fun _ ↦ true,fun _ ↦ true⟩,?_⟩
  intro tags w ω t _
  exact ⟨0,fun _ _ ↦ rfl,fun _ _ ↦ ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,
    fun u v leak ↦ (absence _ _ ω w (ok z tags) u v leak).elim⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
