module

public import Proofs.BeeKEM.Security.SelectLevelsFoldActive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def cost (q : Nat → Nat) (r a : Nat) (z : Nat) := (q z+1)^r + (z^a+1)^4

theorem poly (pq : PolyBound q) (r a : Nat) : PolyBound (cost q r a) :=
  (pow_poly (pq.add (PolyBound.const 1)) r).add
    (pow_poly ((show PolyBound (fun z ↦ z^a) from ⟨a,0,fun _ _ ↦ le_rfl⟩).add
      (PolyBound.const 1)) 4)

variable (d : Target.Selectors m q)

def weightBound (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t →
    Full (Varying.positive q z) k (d z).2.2.1 t ∧
      Cuts.amount (Varying.positive q z) k (d z).2.2.1 t ≤ Nat.log 2 (L z)

theorem poly_iff (p : PublicEvent m) :
    (∃ L, PolyBound L ∧ RealSub q p (safe d L)) ↔
    ∃ L, PolyBound L ∧ RealSub q p (weightBound d L) := by
  constructor
  · rintro ⟨L,pl,sub⟩
    refine ⟨L,pl,fun z k pos le t run yes hit ↦ ?_⟩
    obtain ⟨full,cheap⟩ := sub z k pos le t run yes hit
    exact ⟨full,Cuts.log_lower cheap⟩
  rintro ⟨L,pl,sub⟩
  refine ⟨_,pow_poly (pl.add (PolyBound.const 1)) 4,fun z k pos le t run yes hit ↦ ?_⟩
  obtain ⟨full,cheap⟩ := sub z k pos le t run yes hit
  exact ⟨full,Cuts.log_upper (Nat.succ_pos _) (cheap.trans (Nat.log_mono_right (Nat.le_succ _)))⟩

def counts (r a : Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t →
    Cuts.Active (Varying.positive q z) k (d z).2.2.1 t r (z^a+1)

def current (r a : Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t → Cuts.Current k (d z).2.2.1 t r (z^a+1)

theorem counts_sub (r a : Nat) : RealSub q (counts d r a) (safe d (cost q r a)) :=
  fun _ _ _ _ _ run good hit ↦ Cuts.active_price run hit (Nat.succ_pos _) (good hit)

theorem current_sub (r a : Nat) : RealSub q (current d r a) (safe d (cost q r a)) :=
  fun _ _ _ _ _ run good hit ↦ Cuts.active_price run hit (Nat.succ_pos _)
    (Cuts.current_active run hit (good hit))

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
