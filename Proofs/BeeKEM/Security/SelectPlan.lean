module

public import Proofs.BeeKEM.Security.PlainView
public import Proofs.BeeKEM.Security.SelectCompare
public import Proofs.BeeKEM.Security.GeneralGateBoth
public import Proofs.BeeKEM.Security.SelectPartition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

structure Plan (m q L : Nat) where
  part : Partition m q L
  mask : Slot q → Fin L → Mask m q
  active : ∀ i r, (mask i r).row i = true

def Plan.single (choose : Slot q → Mask m q) (active : ∀ i, (choose i).row i = true) :
    Plan m q 1 where
  part _ _ := 0
  mask i _ := choose i
  active i _ := active i

variable (F : Plan m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

def Ready (A : Player P n m) (k : Nat) (x : Draw P m q h) : Prop :=
  let D := generate m q h hh K e
  ∀ (i : Slot q) (r : Fin L) y,
    let M := F.mask i r
    accept F.part k i r (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) →
      Gate.Passed (check M (table x)) (D.derivedFinal f A k (fun _ ↦ false) (x,y)) ∧
      Screen.Listed (known (book M x)) (Archive.snapshots D k (x,y) (fun _ ↦ false)
        (D.adapt f k x (fun _ ↦ false) A))

section Law

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def Scope (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat) : Prop :=
  ∀ᵐ x ∂draws S m q h, Ready F hh K e f (A (Derived.tags x)) k x

def Original (S : Sources P Unit) (A : Player P n m) (k : Nat) : Prop :=
  Scope F hh K e Data.unchanged S (fun _ ↦ A) k

end Law

def monitor (M : Mask m q) (tab : Table P m q h) (bk : Book P)
    (A : Player P n m) : Player P n m :=
  Gate.player (check M tab) (Screen.player (known bk) A)

theorem queries {A : Player P n m} (M : Mask m q) (tab : Table P m q h) (bk : Book P)
    (limit : Game.QueryBound A (q+1)) :
    Game.QueryBound (monitor M tab bk A) (q+1) := Gate.queries_both _ _ limit

theorem tree_eq (M : Mask m q) (fill : P.SK) {A : Player P n m} (k : Nat)
    (limit : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)
    {x : Draw P m q h} (v : Valid K x) :
    let B := monitor M (table x) (book M x) A
    let I := (generate m q h hh K e).publicInputs (recoinAll M.allow x)
    let J := expose fill (book M x) (Plain.clip q h (stage M hh fill x 0))
    I.tree B k = J.tree B k := by
  intro B I J
  have many := Plain.positive (open_range hh K e (recoinAll M.allow x) k limit room)
  have ls : Screen.Lists I := by
    intro u ps
    simp [I, Data.publicInputs, Function.comp_def]
  exact Gate.player_both_tree (check M (table x)) (known (book M x)) many (J := J) rfl
    (fun p ok ↦ Select.compare M hh fill p.author p.op p.tree v ok.1.1
      ⟨ok.2, ok.1.2.2.1, ok.1.2.1⟩ ok.1.2.2.2)
    ls (lists _ _ _) (agrees_recoinAll M hh fill v e _)

end Proofs.BeeKEM.Security.Live.Wide.Select
