module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchDuo

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

open TracePlan
open Instant (Ledger Mark OldRead)
open AncestorCheck (Token)

variable {hh : 0 < h} {e : Nat} {a : Token m q}

noncomputable def partner (p : Instant.Rule (User m)) (i : Slot q) :=
  other (author p (i.val+1))

structure Pair (p : Instant.Rule (User m)) (i : Slot q) (t : Transcript (User m)) : Prop
    extends Positions p i t where
  distinct : partner p i ≠ author p (i.val+1)
  exact_roster : roster i t = {.inl (partner p i),.inr i}
  older : ∀ e, 0 < e → e ∈ t.dag.atEvent (i.val+1) → Query.update (partner p i) e ∈ t.log →
    e < Scan.lastAdd t.log (t.dag.atEvent (i.val+1)) (partner p i)

theorem match_pair (few : m ≤ 1) (run : Replay.RealLog q hh 1 t)
    (ok : Matching p) (ledger : Ledger p (Reserve.ids m) t)
    (hit : Screen.Accept 1 i.val t) (mark : Mark hh p i t a) :
    a.1 = none ∧ a.2.2.1 = partner p i ∧ Pair p i t := by
  have base := positions ok ledger run.log.toActual hit
  obtain ⟨none,_,_,two⟩ := duo_initial few run hit mark
  have on : Sum.inl a.2.2.1 ∈ roster i t := by rw [two]; exact mem_insert_self ..
  have diff := different run base.writes on
  have eq : partner p i = a.2.2.1 := other_eq few diff
  refine ⟨none,eq.symm,base,?_,?_,?_⟩
  · rwa [eq]
  · rwa [eq]
  rw [eq]
  exact fun _ ↦ prior run hit.2.2 on

theorem Pair.dual (yes : Pair p i t) : 0 < m := by
  by_contra! one
  have diff := yes.distinct
  unfold User at diff
  omega

theorem Pair.previous (yes : Pair p i t) (pos : 0 < last i t (partner p i)) :
    let b := partner p i
    0 < next p b ∧ last i t b = next p b ∧
      next p b < Scan.lastAdd t.log (t.dag.atEvent (i.val+1)) b ∧
      Query.update b (next p b) ∈ t.log ∧
      Query.compromise b (t.dag.atEvent (next p b)) ∉ t.log := by
  let b := partner p i
  have eq := (yes.tips b).resolve_left pos.ne'
  obtain ⟨mem,rot⟩ := Reserve.tip_mem pos
  have first := yes.older _ pos mem rot
  change Query.update b (last i t b) ∈ t.log at rot
  rw [eq] at rot
  have issued := pos.trans_eq eq
  exact ⟨issued,eq,eq.symm.trans_lt first,rot,fun bad ↦ (yes.reads _ _ issued rot).mp bad rfl⟩

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
