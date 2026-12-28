module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofPattern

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

open Levels.Retention (Graded asProfile)

def spike (m : Nat) (j : Slot q) (p : Fin (h+1)) : Replay.Mixed.Seed m q h :=
  (fun _ ↦ decide (1 < p.val),fun u ↦ if u = j then p else ⟨p.val-1,by omega⟩)

theorem spike_graded (m : Nat) (j : Slot q) (p : Fin (h+1)) : Graded (spike m j p) := by
  constructor
  · intro u lt _
    simp only [spike] at lt ⊢
    apply decide_eq_true
    split at lt
    · exact lt
    change 1 < p.val-1 at lt
    omega
  intro u v _
  simp only [spike]
  split_ifs <;> first | omega | (dsimp only; omega)

def Cross (L : Label m q h r l) (y z : Fin (l+1)) :=
  1 < L.1.val ∧ ∃ (j : Slot q) (x : User m), L.2.2 y = .inr j ∧ L.2.2 z = .inl x

theorem cross_of_needs (run : Replay.RealLog q hh k t) (ok : Fixed k i t L)
    (dep : Needs t L y z) (ne : y ≠ z) : Cross L y z := by
  have dist := fun eq ↦ ne (ok.2.2.1.1 eq)
  have pos := ok.1
  have forced (M : Profile m q) (valid : (Evidence.byLog q h 0 t).Valid M)
      (on : On L M y) := on.forced valid pos dep
  cases src : L.2.2 y with
  | inl x =>
    have all := (Strata.flat_graded m q (Fin.last h)).valid run
    have yes := forced (Grow.solo q x) ((Grow.solo_iff x).mpr (all.1 x rfl))
      (by simp [On,src,threshold,level,Grow.solo])
    cases dst : L.2.2 z with
    | inl b =>
      have neq : x ≠ b := fun eq ↦ dist (src.trans ((congrArg _ eq).trans dst.symm))
      simp [On,dst,threshold,min_eq_left (show 1 ≤ L.1.val from pos),level,Grow.solo,neq] at yes
    | inr j => simp [On,dst,threshold,level,Grow.solo,pos.ne'] at yes
  | inr j =>
    have yes := forced _ ((spike_graded m j L.1).valid run)
      (by simp [On,src,threshold,level,asProfile,spike])
    cases dst : L.2.2 z with
    | inl x =>
      refine ⟨?_,j,x,src,dst⟩
      by_contra small
      simp [On,dst,threshold,min_eq_left (show 1 ≤ L.1.val from pos),level,asProfile,spike,small] at yes
    | inr u =>
      have neq : u ≠ j := fun eq ↦ dist (src.trans ((congrArg _ eq.symm).trans dst.symm))
      simp only [On,dst,threshold,level,asProfile,spike,ite_eq_right neq] at yes
      omega

theorem needs_iff (run : Replay.RealLog q hh k t) (ok : Fixed k i t L) :
    Needs t L y z ↔ y = z ∨
      (Cross L y z ∧ ∃ x, L.2.2 z = .inl x ∧ (piece t L y).initial x = true) := by
  constructor
  · intro dep
    refine or_iff_not_imp_left.mpr fun ne ↦ ?_
    have cross := cross_of_needs run ok dep ne
    obtain ⟨_,x,_,dst⟩ := cross.2
    refine ⟨cross,x,dst,?_⟩
    simp only [Needs,On,dst,threshold,min_eq_left (show 1 ≤ L.1.val from ok.1),level] at dep
    cases res : (piece t L y).initial x <;> simp [res] at dep ⊢
  rintro (rfl|⟨_,x,dst,on⟩)
  · exact piece_on ok.1 _
  simp [Needs,On,dst,threshold,level,on]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
