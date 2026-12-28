module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

open Bands (Label Fixed threshold paths)
open Levels.Retention (Good)
open Replay.Nearby (Near)
variable {L : Label m q h r l} {w : Nat}

variable {f : Tokens m q l} {y z : Fin (l+1)}

open Finset

def On (L : Label m q h r l) (M : Profile m q) (y : Fin (l+1)) :=
  threshold L.1.val (L.2.2 y) ≤ level M (L.2.2 y)

def piece (t : Transcript (User m)) (L : Label m q h r l) (y : Fin (l+1)) :=
  base t (pointer L.1 (L.2.2 y))

def Needs (t : Transcript (User m)) (L : Label m q h r l) (y z : Fin (l+1)) :=
  On L (piece t L y) z

def CanSet (i : Slot q) (t : Transcript (User m)) (w : Nat) (L : Label m q h r l)
    (P Q : Finset (Fin (l+1))) :=
  ∃ M, Good (Evidence.byLog q h w t) i M ∧
    (∀ y ∈ P, On L M y) ∧ ∀ z ∈ Q, ¬ On L M z

theorem On.mono (use : On L M y) (le : Contains N M) : On L N y :=
  le_trans use (Retention.level_le le _)

theorem On.forced (use : On L M y) (ok : (Evidence.byLog q h w t).Valid M)
    (pos : 0 < L.1.val) (need : Needs t L y z) : On L M z :=
  On.mono need (TracePlan.least (TracePlan.valid_iff.mp ok).1 ((pointer_iff pos _ _).mpr use))

theorem on_merge : On L (M.merge N) z ↔ On L M z ∨ On L N z := by
  rw [On,Retention.level_merge,le_max_iff]
  rfl

theorem piece_on (high : 0 < L.1.val) (y : Fin (l+1)) : On L (piece t L y) y :=
  (pointer_iff high _ _).mp (base_start _ _)

theorem ListExact.piece_valid (yes : ListExact hh k i t L f) (run : Replay.RealLog q hh k t)
    (le : w ≤ (f y).2.2.2.1.val) :
    (Evidence.byLog q h w t).Valid (piece t L y) :=
  TracePlan.transfer (base_valid run _) (TracePlan.outside_iff.mpr
    ((WithTop.coe_le_coe.mpr le).trans_eq (yes.2 y).2.symm))

theorem ListExact.pattern (yes : ListExact hh k i t L f) (run : Replay.RealLog q hh k t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h) (le : w ≤ k)
    (P Q : Finset (Fin (l+1))) :
    CanSet i t w L P Q ↔
      (∀ y ∈ P, w ≤ (f y).2.2.2.1.val) ∧ (∀ y ∈ P, ∀ z ∈ Q, ¬ Needs t L y z) := by
  constructor
  · rintro ⟨M,ok,use,skip⟩
    exact ⟨fun y mem ↦ ((yes.2 y).window run full yes.1.1 w).mp ⟨M,ok,use y mem⟩,
      fun y mem z atQ dep ↦ skip z atQ ((use y mem).forced ok.1 yes.1.1 dep)⟩
  rintro ⟨early,free⟩
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨_,Retention.mandatory hh (full_lower full le),by simp,fun z _ ↦ ?_⟩
    exact (yes.1.2.2.2 _ (Retention.mandatory hh full)).2 z |>.not_ge
  | @insert y R _ ih =>
    have sub := subset_insert y R
    obtain ⟨M,ok,use,skip⟩ := ih (fun u hu ↦ early u (sub hu)) (fun u hu ↦ free u (sub hu))
    have valid := yes.piece_valid run (early y (mem_insert_self y R))
    have cap : ∀ j, (piece t L y).keep j ≤ h := TracePlan.cap _
    have good : Good (Evidence.byLog q h w t) i (M.merge (piece t L y)) :=
      ⟨Retention.valid_merge ok.1 valid,by rw [Profile.merge]; exact
        (max_eq_left (by rw [ok.2.1]; exact cap i)).trans ok.2.1,
        fun j ↦ max_le (ok.2.2 j) (cap j)⟩
    refine ⟨_,good,fun z hz ↦ on_merge.mpr ?_,fun z hz on ↦ ?_⟩
    · rcases mem_insert.mp hz with rfl|old
      · exact .inr (piece_on yes.1.1 _)
      exact .inl (use z old)
    exact (on_merge.mp on).elim (skip z hz) (free y (mem_insert_self y R) z hz)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
