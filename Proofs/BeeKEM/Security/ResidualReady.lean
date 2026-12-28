module

public import Proofs.BeeKEM.Security.ResidualScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (F : Plan m q L) (ok : Rule m) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

def Qualified (A : Player P n m) (k : Nat) (x : Draw P m q h) : Prop :=
  let D := generate m q h hh K e
  ∀ (i : Slot q) (r : Fin L) y,
    let M := F.mask i r
    accept F.part k i r (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) →
      ok (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) = true →
      Gate.Passed (check M (table x)) (D.derivedFinal f A k (fun _ ↦ false) (x,y)) ∧
      Screen.Listed (known (book M x)) (Archive.snapshots D k (x,y) (fun _ ↦ false)
        (D.adapt f k x (fun _ ↦ false) A))

section Law

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def Covered (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat) : Prop :=
  ∀ᵐ x ∂draws S m q h, Qualified F ok hh K e f (A (Derived.tags x)) k x

end Law

variable (C : Menu m q L) (k : Nat)

def screen (t : Transcript (User m)) : Bool :=
  (List.finRange (q+1)).all fun i ↦
    !(Screen.judge k i.val t) || Scan.rule k i (C.mask i ((C.byLog k).part i t)) t.dag t.log

theorem screen_iff (t : Transcript (User m)) :
    screen C k t = true ↔ ∀ i : Slot q, Screen.Accept k i.val t → C.Covers k i t := by
  simp only [screen, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', Menu.covers_iff, ← Screen.judge_iff]
  apply forall_congr'
  intro i
  cases Screen.judge k i.val t <;> simp

theorem qualified (B : Player P n m) (x : Draw P m q h)
    (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Qualified (C.byLog k) (screen C k) hh K e f B k x := by
  intro i r y M good test
  have got := C.covered ((screen_iff C k _).mp test i good.1)
  dsimp only at got
  rw [good.2] at got
  obtain ⟨a, ctr, challenge⟩ := good.1.2.1
  exact ⟨passed_of_past M hh K e f k x y _ B limit room got.1,
    listed_of_safe M hh K e f k x y _ B i limit good.1.1.1 challenge good.1.2.2
      (safe_of_timed hh K e f k x y _ B good.1.1.1 challenge good.1.2.2 got.2)⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem covered (S : Sources P Unit) (A : Derived.Tagged P n m q)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Covered (C.byLog k) (screen C k) hh K e f S A k :=
  ae_of_all _ fun x ↦ qualified hh K e f C k _ x (limit _) room

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
