module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteScale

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

namespace RouteMenu

open Levels.Assignment
open Levels.RunBook.Repair (expense)
open Varying (height poly_height)
open Registration
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (B : Family.Policies.Rules m q) (D : Prior B) (R : Nat) (d : Target.Selectors m q)

def rest (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ Cuts.Full (Varying.positive q z) k (d z).2.2.1 t ∧
    ∀ a, ¬Assignment.valid (record B R d z k t) ((D z k).book R (L z) a)

theorem gap_iff :
    RealIff q ((rules pm pq pl B D R).gap d (Family.Policies.Slice.clear d))
      (rest B D R d L) := by
  intro z k pos le t run
  rw [rules,EditMenu.gap_iff pm pq _ R d z k pos le t run]
  simp only [EditMenu.far,assign,rest,record,Assignment.valid_iff run,not_le]

theorem rare {z k : Nat} {t : Transcript (User (m z))} (miss : rest B D R d L z k t) :
    (L z+1) * ((D z k).accepted (record B R d z k t)).card < Fintype.card (D z k).samples := by
  refine lt_of_not_ge fun dense ↦ ?_
  obtain ⟨a,ok⟩ := (D z k).covers (R := R) (L := L z) dense
  exact miss.2.2 a ok

def likely (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t → Cuts.Full (Varying.positive q z) k (d z).2.2.1 t →
    near B D R d L z k t

def balanced (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t → Cuts.Full (Varying.positive q z) k (d z).2.2.1 t →
    enough B R d L z k t

theorem unlikely : RealSub q (rest B D R d L) (exceptFor (likely B D R d L)) :=
  fun _ _ _ _ _ _ miss yes ↦ (rare B D R d miss).not_ge (yes miss.1 miss.2.1)

theorem unbalanced (pos : ∀ z, 0 < B.size z) :
    RealSub q (rest B (independent B pos) R d L) (exceptFor (balanced B R d L)) := by
  intro z k _ _ t _ miss yes
  exact (rare B (independent B pos) R d miss).not_ge
    (enough_near B pos R d L z k t (yes miss.1 miss.2.1))

theorem enough_covers (pos : ∀ z, 0 < B.size z)
    {z k : Nat} {t : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t)
    (full : Cuts.Full (Varying.positive q z) k (d z).2.2.1 t) (many : enough B R d L z k t) :
    (rules pm pq pl B (independent B pos) R).covers d z k t :=
  covered pm pq pl B _ R d run hit full (enough_near B pos R d L z k t many)

end RouteMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
