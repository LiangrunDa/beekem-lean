module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofExact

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

abbrev Tokens (m q l : Nat) := Fin (l+1) → Token m q

def ListExact (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (L : Label m q h r l) (f : Tokens m q l) :=
  Fixed k i t L ∧ ∀ y, Exact hh k i t L.1 (L.2.2 y) (f y)

variable {f : Tokens m q l}

theorem ListExact.high (yes : ListExact hh k i t L f)
    (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (ok : (Evidence.byLog q h w t).Valid M) (deep : h ≤ M.keep i) (x : Fin (r+1)) :
    L.1.val ≤ level M (L.2.1 x) := by
  have high := (yes.1.2.2.2 _ (Retention.mandatory hh full)).1 x
  exact high.trans (Retention.level_le (TracePlan.least_required hh ok deep) _)

theorem full_lower (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (le : w ≤ k) : (Evidence.byLog q h w t).optimal.keep i = h :=
  TracePlan.full_of_valid (lower (Evidence.byLog q h k t).optimal_valid le) full.ge

theorem ListExact.subset (yes : ListExact hh k i t L f) (run : Replay.RealLog q hh k t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h) (le : w ≤ k)
    (J : Set (Fin (l+1))) :
    (∃ M, Good (Evidence.byLog q h w t) i M ∧
      ∀ y ∈ J, threshold L.1.val (L.2.2 y) ≤ level M (L.2.2 y)) ↔
      ∀ y ∈ J, w ≤ (f y).2.2.2.1.val := by
  constructor
  · rintro ⟨M,ok,use⟩ y mem
    exact ((yes.2 y).window run full yes.1.1 w).mp ⟨M,ok,use y mem⟩
  intro low
  exact ⟨_,⟨Evidence.optimal_valid _,full_lower full le,Evidence.optimal_le _⟩,
    fun y mem ↦ (yes.2 y).use run yes.1.1 (low y mem)⟩

def reasons (L : Label m q h r l) (i : Slot q) (t : Transcript (User m)) : Tick (Tokens m q l) :=
  Cost.Path.table fun y ↦ first L.1 (L.2.2 y) i t

theorem reasons_exact (run : Replay.RealLog q hh k t) (pos : 0 < k) (len : t.log.length ≤ q+1)
    (hit : Screen.Accept k i.val t) (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (ok : Fixed k i t L) : ListExact hh k i t L (reasons L i t).value := by
  rw [reasons,Cost.Path.table_value]
  refine ⟨ok,fun y ↦ (first_iff run pos len hit full ok.1 (ok.2.2.1.2 y)).mpr ?_⟩
  exact (ok.2.2.2 _ ⟨Evidence.optimal_valid _,full,Evidence.optimal_le _⟩).2 y

theorem reasons_steps (L : Label m q h r l) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) :
    (reasons L i t).steps ≤ (l+1)*(firstFee m q h + 3) + 2 :=
  Cost.Path.table_steps (fun y ↦ first_steps L.1 (L.2.2 y) i len views)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
