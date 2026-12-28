module

public import Proofs.BeeKEM.Security.ResidualReady
public import Proofs.BeeKEM.Security.GeneralSelectRequiredMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

variable (C : Menu m q L) (k : Nat)

def requiredScreen (t : Transcript (User m)) : Bool :=
  (List.finRange (q+1)).all fun i ↦
    !(Screen.judge k i.val t) || Scan.requiredRule k i (C.mask i ((C.byRequired k).part i t)) t.dag t.log

theorem requiredScreen_iff (t : Transcript (User m)) :
    requiredScreen C k t = true ↔ ∀ i : Slot q, Screen.Accept k i.val t → C.CoversRequired k i t := by
  simp only [requiredScreen, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', Menu.coversRequired_iff, ← Screen.judge_iff]
  apply forall_congr'
  intro i
  cases Screen.judge k i.val t <;> simp

theorem requiredScreen_mono (t : Transcript (User m)) (ok : screen C k t = true) :
    requiredScreen C k t = true :=
  (requiredScreen_iff C k t).mpr fun i score ↦
    C.coversRequired_of_latest (C.coversLatest_of_log ((screen_iff C k t).mp ok i score))

theorem outside_required (t : Transcript (User m)) :
    outside (requiredScreen C k) k t ↔
      ∃ i : Slot q, Screen.Accept k i.val t ∧ ¬ C.CoversRequired k i t := by
  rw [outside, Bool.eq_false_iff, Ne, requiredScreen_iff]
  push Not
  exact ⟨fun h ↦ h.2, fun ⟨i,sc,miss⟩ ↦ ⟨sc.1, i, sc, miss⟩⟩

theorem qualified_required (B : Player P n m) (x : Draw P m q h)
    (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Qualified (C.byRequired k) (requiredScreen C k) hh K e f B k x := by
  intro i r y M good test
  have got := C.coveredRequired ((requiredScreen_iff C k _).mp test i good.1)
  dsimp only at got
  rw [good.2] at got
  obtain ⟨a, ctr, challenge⟩ := good.1.2.1
  have views := latest_of_required M hh K e f k x y (fun _ ↦ false) B limit got.1
  have src := views.sources (allocated_derived hh K e f k x y _ B limit room)
  exact ⟨passed_of_sources M hh K e f k x y _ B limit room src,
    listed_of_safe M hh K e f k x y _ B i limit good.1.1.1 challenge good.1.2.2
      (safe_of_timed hh K e f k x y _ B good.1.1.1 challenge good.1.2.2 got.2)⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem covered_required (S : Sources P Unit) (A : Derived.Tagged P n m q)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Covered (C.byRequired k) (requiredScreen C k) hh K e f S A k :=
  ae_of_all _ fun x ↦ qualified_required hh K e f C k _ x (limit _) room

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
