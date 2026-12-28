module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionRaised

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

def Push (k : Nat) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h)
    (a b : Coord m q) : Prop :=
  ∀ M : Profile m q, Good (Evidence.byLog q h k t) i M →
    want c a ≤ level M a → want c b < level M b

theorem push_trans {a b u : Coord m q}
    (ab : Push k i t c a b) (bu : Push k i t c b u) : Push k i t c a u :=
  fun M ok on ↦ bu M ok (ab M ok on).le

theorem push_iff (hh : 0 < h) :
    Push k i t c a b ↔ ¬ (Evidence.byLog q h k t).Valid (raised hh i t c a) ∨
      want c b < level (raised hh i t c a) b := by
  constructor
  · intro edge
    exact or_iff_not_imp_left.mpr fun ok ↦ edge _
      ⟨not_not.mp ok,raised_deep ..,raised_cap hh i t c a⟩ (raised_want ..)
  intro bad M ok on
  rcases bad with no|lt
  · exact (no (raised_good hh ok on).1).elim
  exact lt.trans_le (level_le (raised_le hh ok on) b)

theorem push_zero (hh : 0 < h) :
    Push k i t c a b ↔ Push 0 i t c a b ∨
      TracePlan.expiry (raised hh i t c a).leaves t < (k : WithTop Nat) := by
  rw [push_iff hh,push_iff hh,TracePlan.valid_iff (k := k),TracePlan.outside_iff,not_and_or,not_le]
  tauto

def check (E : Evidence m q h) (M : Profile m q) : Prop :=
  (∀ x, M.initial x = true → E.initial x = true) ∧
    ∀ j, E.allows j M (M.keep j) = true

instance (E : Evidence m q h) (M : Profile m q) : Decidable (check E M) := by
  unfold check
  infer_instance

theorem check_iff {E : Evidence m q h} : check E M ↔ E.Valid M := by
  simp only [check,Evidence.Valid,Evidence.allows_iff]

def conflict (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h)
    (a b : Coord m q) : WithTop Nat :=
  let M := raised hh i t c a
  if check (Evidence.byLog q h 0 t) M ∧ level M b ≤ want c b then TracePlan.expiry M.leaves t
  else 0

theorem conflict_lt (hh : 0 < h) (pos : 0 < k) :
    conflict hh i t c a b < (k : WithTop Nat) ↔ Push k i t c a b := by
  rw [push_zero hh,push_iff hh]
  have gt : (0 : WithTop Nat) < (k : WithTop Nat) := WithTop.coe_lt_coe.mpr pos
  unfold conflict
  dsimp only
  split
  next ok => simp only [check_iff.mp ok.1,not_true_eq_false,ok.2.not_gt,false_or]
  next bad =>
    rw [check_iff,not_and_or,not_le] at bad
    exact iff_of_true gt (.inl bad)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
