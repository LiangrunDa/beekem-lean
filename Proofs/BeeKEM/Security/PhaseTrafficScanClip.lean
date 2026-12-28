module

public import Proofs.BeeKEM.Security.PhaseTrafficScan
public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

variable {m q B W k p u : Nat} {F : Feature m q W} {D : Online m q B}
    {v : Transcript (User m)} {i : Fin B}

variable {t : Transcript (User m)} {lo hi κ : Nat}

def Preserves (F : Feature m q W) : Prop :=
  ∀ (lo hi : Nat) (xs : List (Query (User m))), Serial 1 xs → Serial 1 (window lo hi xs) →
    ∀ j, F.cut j (window lo hi xs) = F.cut j xs

theorem sender_preserves (m q : Nat) : Preserves (Bands.feature m q) := by
  intro lo hi xs old new j
  have eq : (Bands.feature m q).get j (throughRow j (window lo hi xs)) =
      (Bands.feature m q).get j (throughRow j xs) := by
    apply Fin.ext
    let a := (Bands.feature m q).get j (throughRow j (window lo hi xs))
    let b := (Bands.feature m q).get j (throughRow j xs)
    have same (x : User m) : a = Bands.tag x ↔ b = Bands.tag x :=
      (Bands.feature_iff new).trans
        ((changes (window_weakens lo hi xs)).update.trans (Bands.feature_iff old).symm)
    have yes (j : Fin (m+2)) (h : 0 < j.val) : ∃ x, j = Bands.tag x :=
      ⟨⟨j.val-1,by omega⟩,Fin.ext (by change j.val = j.val-1+1; omega)⟩
    change a.val = b.val
    by_cases left : 0 < a.val
    · obtain ⟨x,hit⟩ := yes a left
      exact congrArg Fin.val (hit.trans ((same x).mp hit).symm)
    by_cases right : 0 < b.val
    · obtain ⟨x,hit⟩ := yes b right
      exact congrArg Fin.val (((same x).mpr hit).trans hit.symm)
    omega
  exact congrArg (Feature.key m) eq

theorem shrink (hit : Captures lo hi 0 κ [] t v) (q : Nat) (use : Common.Access m) :
    Neighborhood.Sub (Common.least q use v) (Common.least q use t) := by
  apply Common.least_minimal
  · rw [hit.1,hit.2.1]
    exact (Phase.rostered_iff (window_weakens lo hi _) _ _).mp (Common.least_rostered _ _ _)
  intro j goal
  rw [hit.2.1] at goal
  exact Common.least_target ((target_iff lo hi _ _ j).mpr goal).original

theorem captured (h : Between F k D i t) (same : Preserves F)
    (hit : Captures lo hi 0 κ [] t v) (old : Serial 1 t.log) (new : Serial 1 v.log) :
    Between F k D i v := by
  obtain ⟨a,b⟩ := shrink hit q (Common.all m)
  have eq : (D.planWith F.cut).selected i v = (D.planWith F.cut).selected i t := by
    refine congrArg₂ Mask.mk rfl (funext fun j ↦ ?_)
    change D.read i j (F.cut j v.log) = _
    rw [hit.2.1] at new ⊢
    exact congrArg (D.read i j) (same lo hi t.log old new j)
  constructor
  · rw [eq]
    exact fun x hx ↦ h.initial x (a x hx)
  · rw [eq]
    exact fun j hj ↦ h.row j (b j hj)
  rw [eq,hit.2.1]
  exact (Phase.outsideWallet_iff (window_weakens lo hi _) _ _).mp h.wallet

open Timing
open Bands (Joined Touch snapshots held)
open Frontier (users)
variable {r : Nat} {x : User m} {qs : List (Query (User m))} {g : DAG}

theorem linked (log : EntryLog g qs) (large : LongWindow.Keeps k qs)
    {A B : Finset View} (hA : A ⊆ snapshots qs x) (hB : B ⊆ snapshots qs x) :
    Touch qs x (held q k qs x A) (held q k qs x B) := by
  rcases (held q k qs x A).eq_empty_or_nonempty with none | ⟨d,hd⟩
  · exact .inl none
  rcases (held q k qs x B).eq_empty_or_nonempty with none | ⟨e,he⟩
  · exact .inr (.inl none)
  obtain ⟨p,ld,ud,a,ma,sa,_⟩ := Bands.mem_held.mp hd
  obtain ⟨w,le,ue,b,mb,sb,_⟩ := Bands.mem_held.mp he
  rcases le_total d e with low | low
  · have leak := Bands.mem_snapshots.mp (hB mb)
    have seen : d ∈ b := by
      by_contra no
      exact low.not_gt (log.later leak p ud no e sb ue)
    exact Touch.meet hd (Bands.mem_held.mpr ⟨p,ld,ud,b,mb,seen,large x b leak d⟩)
  have leak := Bands.mem_snapshots.mp (hA ma)
  have seen : e ∈ a := by
    by_contra no
    exact low.not_gt (log.later leak w ue no d sa ud)
  exact Touch.meet (Bands.mem_held.mpr ⟨w,le,ue,a,ma,seen,large x a leak e⟩) he

theorem joined (log : EntryLog g qs) (large : LongWindow.Keeps k qs)
    {A : Finset View} (sub : A ⊆ snapshots qs x) : Joined q k qs x A := by
  induction A using Finset.induction_on with
  | empty => exact .empty
  | @insert a A _ ih =>
    have one : {a} ⊆ snapshots qs x := (Finset.singleton_subset_iff.mpr (sub (Finset.mem_insert_self ..)))
    have tail : A ⊆ snapshots qs x := (Finset.subset_insert ..).trans sub
    rw [← Finset.singleton_union]
    exact Joined.merge (.one a (Bands.mem_snapshots.mp (Finset.singleton_subset_iff.mp one)))
      (ih tail) (linked log large one tail)

theorem long (log : EntryLog t.dag t.log) (seq : Serial 1 t.log)
    (large : LongWindow.Keeps k t.log) (small : (users t.log).card ≤ r)
    (clear : Common.clear q (Common.all m) k t = true) :
    Bands.Mirror.Test r q k t := by
  have ok : Bands.Grouped r q k t.log := Bands.Grouped.of_users _ small
    (fun _ _ mem ↦ List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,Scan.mem_leaks.mpr mem,rfl⟩))
    (fun _ _ ↦ joined log large (Finset.Subset.refl _))
  exact ⟨clear,Bands.Mirror.min_of_enough seq clear (ok.enough log _)⟩

theorem tested (ok : Bands.Mirror.Test r q k t) (seq : Serial 1 t.log) :
    ∃ j, Between (Bands.feature m q) k (Bands.Mirror.basis m q r) j t := by
  obtain ⟨i,yes⟩ := (Bands.Mirror.fits_iff seq).mpr ok
  exact ⟨i,yes.1.1,yes.1.2,yes.2⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
