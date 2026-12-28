module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofCode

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
variable {b : DataSet m q h r l} {u : Transcript (User m)}

def Allows (b : DataSet m q h r l) (w : Nat) (P Q : Finset (Fin (l+1))) :=
  (∀ y ∈ P, w ≤ (b.2.1 y).2.2.2.1.val) ∧ ∀ y ∈ P, ∀ z ∈ Q, b.2.2 y z ≠ 1

def Supports (hh : 0 < h) (k : Nat) (i : Slot q) (b : DataSet m q h r l)
    (t : Transcript (User m)) :=
  Replay.RealLog q hh k t ∧ (Evidence.byLog q h k t).optimal.keep i = h ∧ Records hh k i t b

theorem Supports.pattern (yes : Supports hh k i b t) (le : w ≤ k) (P Q : Finset (Fin (l+1))) :
    CanSet i t w b.1 P Q ↔ Allows b w P Q := by
  rw [yes.2.2.1.pattern yes.1 yes.2.1 le]
  simp only [Allows,Ne,yes.2.2.2]

theorem Supports.same (left : Supports hh k i b t) (right : Supports hh k i b u)
    (le : w ≤ k) (P Q : Finset (Fin (l+1))) :
    CanSet i t w b.1 P Q ↔ CanSet i u w b.1 P Q :=
  (left.pattern le P Q).trans (right.pattern le P Q).symm

theorem Supports.free_iff (left : Supports hh k i b t) (right : Supports hh k i b u)
    (le : w ≤ k) (J : Finset (Fin (l+1))) :
    Free i t w b.1 J ↔ Free i u w b.1 J :=
  forall_congr' fun P ↦ forall_congr' fun _ ↦ left.same right le P _

theorem common (le : w ≤ k) (realized : ∃ t, Supports hh k i b t) :
    ∃ J : Finset (Fin (l+1)), (active b.2.1 w).card ≤ 2*J.card ∧
      ∀ t, Supports hh k i b t → Free i t w b.1 J ∧
        (∀ U, Free i t w b.1 U → U.card ≤ J.card) ∧
        ∃ D : Finset (Profile m q), D.card = 2^J.card ∧
          (∀ M ∈ D, Good (Evidence.byLog q h w t) i M) ∧
          ∀ M ∈ D, ∀ N ∈ D, (∀ y ∈ J, On b.1 M y ↔ On b.1 N y) → M = N := by
  obtain ⟨v,ok⟩ := realized
  obtain ⟨J,_,free,_,_,best,_,big⟩ := ok.2.2.1.dual ok.1 ok.2.1 le
  refine ⟨J,big,fun t hit ↦ ?_⟩
  have here := (ok.free_iff hit le J).mp free
  exact ⟨here,fun U test ↦ best U ((ok.free_iff hit le U).mpr test),here.many⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
