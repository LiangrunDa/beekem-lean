module

public import Proofs.BeeKEM.Security.SelectLevelsRetention

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains extract)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {a b u : Coord m q}
    {c : Seed m q h} {M N : Profile m q} {k R W : Nat} {hh : 0 < h}
    {L J : Finset (Coord m q)}

def pin (hh : 0 < h) (i : Slot q) (c : Seed m q h) : Coord m q → Address m q h
  | .inl x => if c.1 x then init x else Links.root hh i
  | .inr j =>
    if pos : 0 < (c.2 j).val then focus j ⟨(c.2 j).val-1,by omega⟩
    else Links.root hh i

theorem pin_iff (hh : 0 < h) (high : M.keep i = h) :
    M.mark (pin hh i c a) = true ↔ want c a ≤ level M a := by
  cases a with
  | inl x =>
    cases w : c.1 x
    · simp only [pin,w,Bool.false_eq_true,↓reduceIte,Links.root_mark hh,high,want,
        Bool.toNat_false,Nat.zero_le,le_refl]
    simp only [pin,w,↓reduceIte,init,Profile.mark,want,level]
    cases M.initial x <;> decide
  | inr j =>
    rw [pin,want,level]
    split
    · simp only [focus,Profile.mark,decide_eq_true_eq]
      omega
    rw [Links.root_mark hh,high]
    omega

def raised (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h)
    (a : Coord m q) :=
  (required hh i t).merge (extract (Evidence.byLog q h 0 t) (pin hh i c a))

theorem raised_deep (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h)
    (a : Coord m q) : (raised hh i t c a).keep i = h := by
  simp only [raised,Profile.merge,TracePlan.required_deep]
  exact max_eq_left (TracePlan.cap ..)

theorem raised_cap (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h)
    (a : Coord m q) (j : Slot q) : (raised hh i t c a).keep j ≤ h :=
  max_le (TracePlan.required_cap hh i t j) (TracePlan.cap ..)

theorem raised_want (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h)
    (a : Coord m q) : want c a ≤ level (raised hh i t c a) a := by
  apply (pin_iff hh (raised_deep hh i t c a)).mp
  rw [raised,Profile.merge_mark]
  exact .inr (TracePlan.start _ _)

theorem raised_le (hh : 0 < h) (ok : Good (Evidence.byLog q h k t) i M)
    (w : want c a ≤ level M a) : Contains M (raised hh i t c a) := by
  have one := TracePlan.least_required hh ok.1 ok.2.1.ge
  have two := TracePlan.least (TracePlan.valid_iff.mp ok.1).1 ((pin_iff hh ok.2.1).mpr w)
  refine ⟨fun x on ↦ ?_,fun j ↦ max_le (one.2 j) (two.2 j)⟩
  rcases Bool.or_eq_true_iff.mp on with l|r
  · exact one.1 x l
  exact two.1 x r

theorem raised_good (hh : 0 < h) (ok : Good (Evidence.byLog q h k t) i M)
    (w : want c a ≤ level M a) : Good (Evidence.byLog q h k t) i (raised hh i t c a) := by
  have seen := (pin_iff hh ok.2.1).mpr w
  obtain ⟨zero,free⟩ := TracePlan.valid_iff.mp ok.1
  have first := (TracePlan.full_iff hh).mp ok.full
  have ok₀ := valid_merge (TracePlan.required_valid hh first.1) (TracePlan.extract_valid zero seen)
  have sub := (raised_le hh ok w).leaves
  exact ⟨TracePlan.transfer ok₀ (free.down sub.1 sub.2),raised_deep ..,raised_cap hh i t c a⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
