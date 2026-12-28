module

public import Proofs.BeeKEM.Security.PhaseTrafficGuardLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Guard

open Wide.Select.Common.Pack
open Learning (Replayed Ground)
variable {B W p : Nat} {l : Wide.Slot q}

open Common (ValidMask)

def subset (M N : Mask m q) : Bool :=
  (List.finRange (m+1)).all (fun x ↦ !M.initial x || N.initial x) &&
  (List.finRange (q+1)).all (fun l ↦ !M.row l || N.row l)

theorem subset_iff {M N : Mask m q} : subset M N = true ↔ Neighborhood.Sub M N := by
  simp only [subset,Neighborhood.Sub,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_true_left]
  apply and_congr
  · exact forall_congr' fun x ↦ by cases M.initial x <;> simp
  · exact forall_congr' fun l ↦ by cases M.row l <;> simp

variable (D : Online m q B) (F : Feature m q W) (b : Fin B)

def localMask (xs : List (Query (User m))) : Mask m q :=
  ⟨D.initial b, fun j ↦ D.read b j (F.cut j xs)⟩

def program (D : Online m q B) (F : Feature m q W) : Online m q B where
  initial := D.initial
  read idx i xs := subset (rosterLeast (Bands.decode xs) (complete xs) i) (localMask D F idx xs)

def guarded (t : Transcript (User m)) : Mask m q :=
  ((program D F).planWith throughRow).selected b t

variable (t : Transcript (User m))

theorem initial_eq : (guarded D F b t).initial = ((D.planWith F.cut).selected b t).initial := rfl

theorem visible (actual : Replayed t) (le : j ≤ i) :
    (localMask D F b (throughRow i t.log)).row j = ((D.planWith F.cut).selected b t).row j := by
  change D.read b j (Feature.key _ (F.get j (throughRow j (throughRow i t.log)))) =
    D.read b j (Feature.key _ (F.get j (throughRow j t.log)))
  rw [shorter actual.serial (Nat.succ_pos _) le]

theorem row_iff (actual : Replayed t) (i : Wide.Slot q) :
    (guarded D F b t).row i = true ↔ Neighborhood.Sub (rosterLeast t.dag t.log i) ((D.planWith F.cut).selected b t) := by
  change subset (rosterLeast (graph t i) (part t i) i) (localMask D F b (throughRow i t.log)) =
    true ↔ _
  rw [subset_iff,← least_eq actual i]
  refine and_congr Iff.rfl (forall_congr' fun j ↦ imp_congr_right fun hit ↦ ?_)
  rw [visible D F b t actual (rosterLeast_row.mp hit).depends.le]

theorem sub (actual : Replayed t) : Neighborhood.Sub (guarded D F b t) ((D.planWith F.cut).selected b t) := by
  refine ⟨fun _ h ↦ h,fun i h ↦ ?_⟩
  exact ((row_iff D F b t actual i).mp h).2 _ (rosterLeast_active ..)

theorem rostered (actual : Replayed t) : (guarded D F b t).Rostered t.dag t.log := by
  intro i mark
  have part := (row_iff D F b t actual i).mp mark
  have full := rosterLeast_rostered t.dag t.log i
  have step := full i (rosterLeast_active ..)
  refine ⟨fun x need ↦ part.1 x (step.1 _ need), ?_⟩
  intro j edge
  apply (row_iff D F b t actual j).mpr
  obtain ⟨a,r⟩ := rosterLeast_subset full (step.2 _ edge)
  exact ⟨fun x h ↦ part.1 x (a _ h),fun l h ↦ part.2 l (r _ h)⟩

theorem maximal (actual : Replayed t) {M : Mask m q} (closed : M.Rostered t.dag t.log)
    (below : Neighborhood.Sub M ((D.planWith F.cut).selected b t)) : Neighborhood.Sub M (guarded D F b t) := by
  refine ⟨below.1,?_⟩
  intro i mark
  apply (row_iff D F b t actual i).mpr
  obtain ⟨a,r⟩ := rosterLeast_subset closed mark
  exact ⟨fun x h ↦ below.1 x (a _ h),fun l h ↦ below.2 l (r _ h)⟩

theorem inherits (actual : Replayed t) (wallet : ((D.planWith F.cut).selected b t).OutsideWallet t.log k) :
    (guarded D F b t).OutsideWallet t.log k :=
  wallet.down (sub D F b t actual).1 (sub D F b t actual).2

theorem valid_for (actual : Replayed t) {use : Common.Access m}
    (initial : ∀ x, (Common.least q use t).initial x = true → ((D.planWith F.cut).selected b t).initial x = true)
    (row : ∀ s, (Common.least q use t).row s = true → ((D.planWith F.cut).selected b t).row s = true)
    (wallet : ((D.planWith F.cut).selected b t).OutsideWallet t.log k) : ValidMask use k t (guarded D F b t) :=
  let cover := maximal D F b t actual (Common.least_rostered q use t) ⟨initial,row⟩
  ⟨fun _ hit ↦ cover.2 _ (Common.least_target hit),rostered D F b t actual,
    inherits D F b t actual wallet⟩

theorem valid (actual : Replayed t)
    (initial : ∀ x, (Common.least q (Common.all m) t).initial x = true → ((D.planWith F.cut).selected b t).initial x = true)
    (row : ∀ s, (Common.least q (Common.all m) t).row s = true → ((D.planWith F.cut).selected b t).row s = true)
    (wallet : ((D.planWith F.cut).selected b t).OutsideWallet t.log k) : ValidMask (Common.all m) k t (guarded D F b t) :=
  valid_for D F b t actual initial row wallet

end Guard
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
