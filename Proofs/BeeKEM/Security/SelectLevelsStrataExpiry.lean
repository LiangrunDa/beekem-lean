module

public import Proofs.BeeKEM.Security.SelectLevelsStrataCapacity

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

open TracePlan (extract expiry)

def layer (j : Slot q) (t : Transcript (User m)) (l : Fin h) :=
  extract (Evidence.byLog q h 0 t) (focus j l)

theorem layer_valid (run : Replay.RealLog q hh k t) (j : Slot q) (l : Fin h) :
    (Evidence.byLog q h 0 t).Valid (layer j t l) := by
  have v := (flat_graded (h := h) m q ⟨h,Nat.lt_succ_self h⟩).valid run
  exact TracePlan.extract_valid v (decide_eq_true l.isLt)

theorem layer_iff (run : Replay.RealLog q hh k t) (l : Fin h) :
    l.val < (Evidence.byLog q h k t).optimal.keep j ↔
      (layer j t l).leaves.OutsideWallet t.log k := by
  constructor
  · intro high
    obtain ⟨v,free⟩ := TracePlan.valid_iff.mp (Evidence.byLog q h k t).optimal_valid
    have mark : (Evidence.byLog q h k t).optimal.mark (focus j l) = true :=
      decide_eq_true high
    have sub := (TracePlan.least v mark).leaves
    exact free.down sub.1 sub.2
  intro free
  have v := TracePlan.transfer (layer_valid run j l) free
  have on : (layer j t l).mark (focus j l) = true := TracePlan.start _ _
  exact of_decide_eq_true (v.mark_optimal on)

def expiryAt (H : Nat) (j : Slot q) (t : Transcript (User m)) (d : Nat) : WithTop Nat :=
  if p : 0 < d ∧ d ≤ H then expiry (layer j t (⟨d-1,(Nat.sub_lt p.1 Nat.one_pos).trans_le p.2⟩ : Fin H)).leaves t else ⊤

theorem expiry_top (hh : 0 < h) (j : Slot q) (t : Transcript (User m)) :
    expiryAt h j t h = TracePlan.ceiling hh j t := by
  rw [expiryAt,dite_eq_left (And.intro hh le_rfl)]
  rfl

theorem short_iff (run : Replay.RealLog q hh k t) (cap : d ≤ h) :
    (Evidence.byLog q h k t).optimal.keep j < d ↔ expiryAt h j t d < ↑k := by
  by_cases pos : 0 < d
  · rw [expiryAt,dite_eq_left (And.intro pos cap),← not_le,← not_le,← TracePlan.outside_iff,
      ← layer_iff run]
    change (¬d ≤ _) ↔ (¬d-1 < (Evidence.byLog q h k t).optimal.keep j)
    omega
  have zero : d = 0 := by omega
  simp [zero,expiryAt]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata
