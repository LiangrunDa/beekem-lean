module

public import Proofs.BeeKEM.Security.SelectLevelsNamesLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan
open Replay.Mixed (Seed encode)

abbrev Mask (m : Nat) := User m → Bool

def permits (q k : Nat) (t : Transcript (User m)) (u : User m) : Prop :=
  Common.Pack.Labeling.permitted (q := q) k t (.inl u) = true

def Covers (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : Mask m) :=
  (∀ u, (required hh i t).initial u = true → b u = true) ∧
    ∀ u, b u = true → permits q k t u

theorem forced {M : Profile m q} (valid : (Evidence.byLog q h k t).Valid M)
    (top : h ≤ M.keep i) : Covers hh k i t M.initial :=
  ⟨(TracePlan.least_required hh valid top).1,valid.1⟩

theorem replace {M : Profile m q} (ok : (Evidence.byLog q h k t).Valid (required hh i t))
    (same : M.keep = (required hh i t).keep) (safe : Covers hh k i t M.initial) :
    (Evidence.byLog q h k t).Valid M := by
  refine ⟨safe.2,fun j ↦ ?_⟩
  have strong : Evidence.Stronger h (q+1) M (required hh i t) :=
    ⟨safe.1,fun a _ ↦ (min_le_left _ _).trans (congrFun same.symm a).le⟩
  exact (ok.2 j).mono (congrFun same j).le strong j.isLt.le

theorem valid_iff {M : Profile m q} (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) (same : M.keep = (required hh i t).keep) :
    (Evidence.byLog q h k t).Valid M ↔ CheckedOld hh k i t ∧ Covers hh k i t M.initial := by
  constructor
  · intro valid
    have deep : h ≤ M.keep i := by rw [same,required_deep]
    exact ⟨(run.checked hit).mp (full_of_valid valid deep),forced valid deep⟩
  rintro ⟨old,yes⟩
  have ok := (Cone.valid_seed_iff run hit).mpr old
  rw [Cone.encode_seed run hit.2.2] at ok
  exact replace ok same yes

def patch (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (b : Mask m) : Seed m q h :=
  (b,(Cone.seed hh i (Cone.stamp (i.val+1) t)).2)

theorem patch_iff (same : alike (i.val+1) t r) (left : Replay.RealLog q hh k t)
    (right : Replay.RealLog q hh k' r) (up : IsUpdate t.log (i.val+1))
    (hit : Screen.Accept k' i.val r) (b : Mask m) :
    (Evidence.byLog q h k' r).Valid (encode i (patch hh i t b)) ↔
      CheckedOld hh k' i r ∧ Covers hh k' i r b := by
  have row : (encode i (patch hh i t b)).keep = (required hh i r).keep := by
    change (encode i (Cone.seed hh i (Cone.stamp (i.val+1) t))).keep = _
    rw [Cone.encode_seed left up,keep_eq same left right up hit.2.2]
  exact valid_iff right hit row

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
