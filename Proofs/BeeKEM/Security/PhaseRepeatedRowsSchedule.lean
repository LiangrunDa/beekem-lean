module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsWindow
public import Proofs.BeeKEM.Security.CommonPackSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {P : Nat → Suite} {n m q l r d h : Nat → Nat}

open MeasureTheory Batch.Path
open scoped ENNReal

def protocol (m q l : Nat → Nat) : Online.Schedule m q (fun _ ↦ 1) :=
  Online.earlier (fun _ ↦ Nat.succ_pos 0) (series m q l)

abbrev fixed (l r d : Nat → Nat) :=
  protocol (Series.people l) (Series.queries l r d) l

theorem reads {bits : Nat → Nat} (A : Derived.Actors P bits m q) :
    (protocol m q l).Reads A :=
  Online.Schedule.reads_all _ (fun _ _ ↦ rfl) A

theorem full (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (positive n z))
    (A : Derived.Actors P (positive n) m q)
    (shape : ∀ z tags, Realized (l z) (A z tags)) (z k : Nat) (w : Nat → Bool)
    (x : Draw (P z) (m z) (q z) (h z)) (y : Nat → Bits (positive n z)) :
    let D := generate _ _ _ (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k w (x,y))
    let F := protocol m q l
    Game.Accept k true t → ∃ i, Common.ValidMask (F.use z k) k t
      (((F.table z k).planWith (F.slice z k)).selected i t) :=
  covered hh K e f A shape z k w x y (Common.all _)

theorem all_segments (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (positive n z))
    (A : Derived.Actors P (positive n) m q)
    (shape : ∀ z tags, Realized (l z) (A z tags)) (z k : Nat) (w : Nat → Bool)
    (x : Draw (P z) (m z) (q z) (h z)) (y : Nat → Bits (positive n z)) (lo hi : Nat) :
    let D := generate _ _ _ (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k w (x,y))
    Game.Accept k true t → ((protocol m q l).designs z k).ok (clip lo hi t) = true := by
  intro D t yes
  have ok := realized (q := q z) D (f z) k w (x,y) (Common.all _) (shape z (Derived.tags x)) yes.1
  apply (RowPlan.earliest_iff ..).mpr
  exact ⟨0,weakened (window_weakens lo hi t.log) (by rfl) ok⟩

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
