module

public import Proofs.BeeKEM.Security.SelectLevelsStrataDebt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)
open LeafChoice (blocked)

variable {t : Transcript (User m)} {i j u : Slot q} {x : User m}
    {k R W d : Nat} {hh : 0 < h} {M N : Profile m q}

open TracePlan (CheckedOld Regular Unseen)
open Participation (Denied Within)

def Excess (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    CheckedOld hh k i t ∧ ¬ Fits hh k R i t

def Affordable (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Within hh k R i t ∨ ∃ r, debt h k i t (cut h r i t) + 2^r ≤ R+1

def Stable (h k r b : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t → ¬ (Profile.entire m q).OutsideWallet t.log k →
    Regular i t ∧ ¬ Unseen i t ∧ debt h k i t (cut h r i t) ≤ b+1

variable (run : Replay.RealLog q hh k t)
include run

theorem pending_iff :
    pending (catalog m q hh) k R i t ↔ Denied hh k i t ∨ Excess hh k R i t := by
  rw [pending,catalog_iff run]
  constructor
  · rintro ⟨hit,no,blocked⟩
    by_cases yes : CheckedOld hh k i t
    · exact .inr ⟨hit,blocked,yes,fun ok ↦ no ⟨(run.checked hit).mpr yes,ok⟩⟩
    exact .inl ⟨hit,yes⟩
  rintro (bad|bad)
  · exact ⟨bad.1,fun ok ↦ bad.2 ((run.checked bad.1).mp ok.1),Participation.denied_not_free bad⟩
  exact ⟨bad.1,fun ok ↦ bad.2.2.2 ok.2,bad.2.1⟩

variable (pos : 0 < k)
include pos

theorem no_excess (paid : Affordable hh k R i t) : ¬ Excess hh k R i t := by
  rintro ⟨hit,_,yes,no⟩
  apply no
  rcases paid with leaf|⟨r,le⟩
  · exact .inl (Participation.within_le run pos hit leaf)
  exact fits_cut run ((run.checked hit).mpr yes) hit.2.2 r le

theorem no_pending {r b : Nat} (ok : Stable h k r b i t) :
    ¬ pending (catalog m q hh) k (b+(2^r-1)+1) i t := by
  intro bad
  obtain ⟨reg,seen,paid⟩ := ok bad.1 bad.2.2
  have top := (run.full bad.1 reg pos).mpr seen
  exact bad.2.1 ((catalog_iff run).mpr ⟨top,fits_cut run top bad.1.2.2 r (by omega)⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata
