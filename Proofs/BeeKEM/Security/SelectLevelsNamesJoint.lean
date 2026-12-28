module

public import Proofs.BeeKEM.Security.SelectLevelsNamesMask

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

abbrev Region (m : Nat) := Nat → Transcript (User m) → Prop

variable {p : Region m}

def Real (hh : 0 < h) (i : Slot q) (p : Region m) :=
  ∀ k t, p k t → Replay.RealLog q hh k t ∧ Screen.Accept k i.val t

def Uniform (i : Slot q) (p : Region m) :=
  ∀ k t, p k t → ∀ l r, p l r → alike (i.val+1) t r

def Reviewed (hh : 0 < h) (i : Slot q) (p : Region m) :=
  ∀ k t, p k t → CheckedOld hh k i t

def Agrees (hh : 0 < h) (i : Slot q) (p : Region m) :=
  ∀ k t, p k t → ∀ l r, p l r →
    ∀ u, (required hh i t).initial u = true → permits q l r u

def Joint (h : Nat) (i : Slot q) (p : Region m) :=
  ∃ x : Seed m q h, ∀ k t, p k t → (Evidence.byLog q h k t).Valid (encode i x)

theorem Joint.agrees (ok : Joint h i p) : Agrees hh i p := by
  obtain ⟨x,yes⟩ := ok
  have safe : ∀ k t, p k t → Covers hh k i t x.1 :=
    fun k t mem ↦ forced (yes k t mem) (Replay.Mixed.deep i x).ge
  exact fun k t ht l r hr u on ↦ (safe l r hr).2 u ((safe k t ht).1 u on)

theorem Joint.reviewed (ok : Joint h i p) (real : Real hh i p) : Reviewed hh i p := by
  obtain ⟨x,yes⟩ := ok
  intro k t mem
  obtain ⟨run,hit⟩ := real k t mem
  exact (run.checked hit).mp (full_of_valid (yes k t mem) (Replay.Mixed.deep i x).ge)

noncomputable def union (hh : 0 < h) (i : Slot q) (p : Region m) : Mask m := by
  classical
  exact fun u ↦ decide (∃ k t, p k t ∧ (required hh i t).initial u = true)

theorem Agrees.covers (ok : Agrees hh i p) (mem : p k t) :
    Covers hh k i t (union hh i p) := by
  classical
  refine ⟨fun u on ↦ decide_eq_true ⟨k,t,mem,on⟩,?_⟩
  intro u on
  obtain ⟨l,r,hr,forced⟩ := of_decide_eq_true on
  exact ok l r hr k t mem u forced

theorem joint_iff (real : Real hh i p) (same : Uniform i p) :
    Joint h i p ↔ Reviewed hh i p ∧ Agrees hh i p := by
  refine ⟨fun ok ↦ ⟨ok.reviewed real,ok.agrees⟩,?_⟩
  rintro ⟨old,agree⟩
  by_cases any : ∃ k t, p k t
  · obtain ⟨k,t,ht⟩ := any
    obtain ⟨first,one⟩ := real k t ht
    refine ⟨patch hh i t (union hh i p),fun l r hr ↦ ?_⟩
    obtain ⟨second,two⟩ := real l r hr
    exact (patch_iff (same k t ht l r hr) first second one.2.2 two _).mpr
      ⟨old l r hr,agree.covers hr⟩
  exact ⟨default,fun k t ht ↦ (any ⟨k,t,ht⟩).elim⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
