module

public import Proofs.BeeKEM.Security.PhaseRepeatedGame
public import Proofs.BeeKEM.Security.PhaseStatic
public import Proofs.BeeKEM.Security.LiveGrowingFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

open MeasureTheory Wide Wide.Select Wide.Select.Common Batch.Path
open scoped ENNReal

def Realized (m : Nat) (A : Phase.Player U P (n+1)) : Prop :=
  ∃ a b xs choose, (a :: b :: xs).Nodup ∧ xs.length = m ∧ A = actor a b xs choose

theorem Realized.checked {m l : Nat} {Ω : Type} {A : Phase.Player (User m) P (n+1)}
    (played : Realized l A) (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (x : Ω) (t : Nat → Bits (n+1)) (w : Nat → Bool)
    (yes : Game.Accept k true ((D.derived f).game.run A k w (x,t))) :
    check (Branch.menu m q (l+5)) (Common.all m) k
      ((D.derived f).game.run A k w (x,t)) = true := by
  obtain ⟨a,b,xs,choose,good,rfl,rfl⟩ := played
  exact Cycles.checked D f k x t w good choose _ yes

theorem Realized.reads {l : Nat} {A : Phase.Player U P (n+1)} (played : Realized l A) :
    ReadsEach A 1 := by
  obtain ⟨a,b,xs,choose,_,_,rfl⟩ := played
  exact Cycles.reads a b xs choose

abbrev positive (n : Nat → Nat) := fun z ↦ n z + 1

def menus (m q l : Nat → Nat) : ∀ z, Nat → Common.Menu (m z) (q z) (Wide.budget q z) :=
  fun z _ ↦ Branch.menu (m z) (q z) (l z+5)

section Family

variable {P : Nat → Suite} {n m q h l : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem frozen_rare (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (positive n z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (positive n z))
    (A : Derived.Actors P (positive n) m q)
    (shape : ∀ z tags, Realized (l z) (A z tags)) :
    Auto.RareError (fun z ↦ Partition.singles (q z)) (Auto.frozen (menus m q l)) hh K e S f A := by
  apply Auto.frozen_rare _ _ _ _ _ _ _ (fun _ _ _ _ ↦ rfl)
  intro z k _
  refine ae_of_all _ ?_
  intro x i t _ yes
  exact (shape z (Derived.tags x)).checked (generate _ _ _ (hh z) (K z) (e z))
    (f z) k x t (switch (i.val+1)) yes

end Family

namespace All

open Growing.All (People second guests distinct size)

def stage (m : Nat) (choose : Bool → Rounds) : Wide.Player P (n+1) (m+1) :=
  actor 0 (second m) (guests m) choose

theorem shape (m : Nat) (choose : Bool → Rounds) :
    Realized m (stage (P := P) (n := n) m choose) :=
  ⟨_,_,_,_,distinct m,size m,rfl⟩

theorem bound (m : Nat) (choose : Bool → Rounds) :
    Game.QueryBound (stage (P := P) (n := n) m choose) (budget m choose) := by
  have limit := query_bound (P := P) (n := n) 0 (second m) (guests m) choose
  rw [Growing.All.size] at limit
  exact limit

end All
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
