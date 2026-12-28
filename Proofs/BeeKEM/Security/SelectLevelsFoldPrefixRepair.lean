module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixMistakes

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

variable {C : Policy m q} {X : Transcript (User m) → Prop}

variable (real : Real hh k i X)
include real

theorem repair {D : Patch m q} (ok : Compatible hh k i X) (mem : X t)
    (init : D.initial = start hh i X)
    (exactly : ∀ j v, v ∈ D.words j ↔ v ∈ mistakes hh k i C X j) :
    Correct hh k i (D.apply C) t := by
  have base := union_correct ok mem
  have same {r} (x : X r) {j : Slot q} (eq : word (j.val+1) r = word (j.val+1) t) :
      C.rows r j = C.rows t j :=
    C.past _ _ _ (joint_of_word (real _ x).1 (real _ mem).1 (Nat.succ_pos _) eq)
  have flip (j) : (D.apply C).rows t j ≠ C.rows t j ↔
      word (j.val+1) t ∈ mistakes hh k i C X j := (D.changed C t j).trans (exactly j _)
  refine ⟨fun b on ↦ (congrFun init b).trans (base.on b on),
    fun b off ↦ (congrFun init b).trans (base.off b off),?_,?_⟩
  · intro j yes
    cases val : C.rows t j with
    | false =>
      have diff := (flip j).mpr ⟨t,mem,Or.inl ⟨yes,val⟩,rfl⟩
      rw [← Bool.not_eq_false]
      exact val ▸ diff
    | true =>
      apply Eq.trans _ val
      by_contra ne
      obtain ⟨r,x,err,eq⟩ := (flip j).mp ne
      rcases err with ⟨_,no⟩|⟨held,_⟩
      · exact Bool.noConfusion (no.symm.trans ((same x eq).trans val))
      exact (ok t mem r x).2 j yes held eq.symm
  intro j no
  cases val : C.rows t j with
  | true =>
    have diff := (flip j).mpr ⟨t,mem,Or.inr ⟨no,val⟩,rfl⟩
    rw [← Bool.not_eq_true]
    exact val ▸ diff
  | false =>
    apply Eq.trans _ val
    by_contra ne
    obtain ⟨r,x,err,eq⟩ := (flip j).mp ne
    rcases err with ⟨yes,_⟩|⟨_,on⟩
    · exact (ok r x t mem).2 j yes no eq
    exact Bool.noConfusion (on.symm.trans ((same x eq).trans val))

theorem patch_iff :
    (∃ D : Patch m q, D.Small L ∧ ∀ t, X t → Covers ((D.policy C i).atLog t) hh k i t) ↔
      Compatible hh k i X ∧ Thin hh k i C X L := by
  constructor
  · rintro ⟨D,small,all⟩
    exact ⟨(possible_iff real).mp ⟨_,all⟩,thin_of small fun t x ↦
      (lock_iff (real _ x).1 (real _ x).2).mp (all t x)⟩
  rintro ⟨ok,few⟩
  choose ws le valid exacts using list_of real few
  let D : Patch m q := ⟨start hh i X,ws⟩
  refine ⟨D,⟨le,valid⟩,fun t x ↦ (lock_iff (real _ x).1 (real _ x).2).mpr ?_⟩
  exact repair real ok x rfl exacts

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
