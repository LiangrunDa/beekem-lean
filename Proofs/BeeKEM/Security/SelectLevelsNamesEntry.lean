module

public import Proofs.BeeKEM.Security.SelectLevelsNamesForm

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan
open Participation (authors mem_authors)
open LeafChoice (blocked mem_blocked)

variable {u : User m}

open Replay.Mixed (Seed encode)

abbrev Entry (m q : Nat) := Form q × Finset (User m)

def mask (A : Finset (User m)) : Mask m := fun u ↦ decide (u ∈ A)

def mandatory (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  univ.filter fun u ↦ (required hh i t).initial u = true

theorem mem_mandatory : u ∈ mandatory hh i t ↔ (required hh i t).initial u = true := by
  simp only [mandatory,mem_filter,mem_univ,true_and]

theorem covers_iff {A : Finset (User m)} : Covers hh k i t (mask A) ↔
    mandatory hh i t ⊆ A ∧ Disjoint A (blocked k t) := by
  simp only [Covers,mask,decide_eq_true_eq,permits_iff,disjoint_left,subset_iff,mem_mandatory]

def Appears (hh : 0 < h) (i : Slot q) (s : Form q) (t : Transcript (User m)) :=
  form i t = s ∧ IsUpdate t.log (i.val+1) ∧ ∃ k, Replay.RealLog q hh k t

noncomputable def seed (hh : 0 < h) (i : Slot q) (e : Entry m q) : Seed m q h := by
  classical
  exact if avail : ∃ t : Transcript (User m), Appears hh i e.1 t then
    patch hh i avail.choose (mask e.2)
  else default

theorem seed_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    {e : Entry m q} (eq : form i t = e.1) :
    (Evidence.byLog q h k t).Valid (encode i (seed hh i e)) ↔
      CheckedOld hh k i t ∧ mandatory hh i t ⊆ e.2 ∧ Disjoint e.2 (blocked k t) := by
  classical
  have avail : ∃ s : Transcript (User m), Appears hh i e.1 s :=
    ⟨t,eq,hit.2.2,k,run⟩
  obtain ⟨shape,up,l,left⟩ := avail.choose_spec
  rw [seed,dite_eq_left avail,patch_iff (form_iff.mp (shape.trans eq.symm)) left run up hit,
    covers_iff]

def FitsEntry (k : Nat) (i : Slot q) (t : Transcript (User m)) (e : Entry m q) :=
  form i t = e.1 ∧ untouched i t ⊆ e.2 ∧ Disjoint e.2 (blocked k t)

theorem regular_seed_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (reg : Regular i t) {e : Entry m q} (eq : form i t = e.1) :
    (Evidence.byLog q h k t).Valid (encode i (seed hh i e)) ↔ FitsEntry k i t e := by
  have actual : mandatory hh i t = untouched i t :=
    Finset.ext fun _ ↦ mem_mandatory.trans (initial_iff run hit reg)
  rw [seed_iff run hit eq,actual,checked_iff run hit reg,FitsEntry,and_iff_right eq]
  exact and_iff_right_of_imp fun yes ↦ Disjoint.mono_left yes.1 yes.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
