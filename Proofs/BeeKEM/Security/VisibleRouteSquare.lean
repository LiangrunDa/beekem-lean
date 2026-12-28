module

public import Proofs.BeeKEM.Security.VisibleRouteCouple

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Square

def width (k a j d : Nat) :=
  min k (if d < a then if d < j then a+1 else a else if d = a then j-a else 0)

def plan (U : Type) (k a j : Nat) : Veil.Plan U :=
  fun d _ ↦ ⟨width k a j d,8⟩

theorem begin_eq (k a d : Nat) :
    width k a 0 d = if d < a then min k a else 0 := by
  simp only [width,Nat.not_lt_zero,ite_false,Nat.zero_sub,ite_self]
  split <;> simp

theorem end_eq (k a d : Nat) : width k a (2*a+1) d = width k (a+1) 0 d := by
  rw [begin_eq,width]
  split_ifs <;> omega

theorem shift (U : Type) (k a : Nat) : plan U k a (2*a+1) = plan U k (a+1) 0 := by
  funext d x
  simp only [plan,end_eq]

theorem le (k a j d : Nat) (bound : j ≤ 2*a+1) :
    width k a j d ≤ min (a+1) k := by
  unfold width
  split_ifs <;> omega

theorem early (k a j d : Nat) (yes : width k a j d ≠ 0) : d ∈ Finset.range (a+1) := by
  rw [Finset.mem_range]
  unfold width at yes
  split_ifs at yes <;> omega

theorem zero (k d : Nat) : width k 0 0 d = 0 := by simp [begin_eq]

def row (a j : Nat) := min a j

def column (a j : Nat) := if j < a then a else j-a

theorem change (k a j d : Nat) :
    width k a (j+1) d =
      if d = row a j then min k (column a j + 1) else width k a j d := by
  unfold width row column
  split_ifs <;> omega

theorem before (k a j : Nat) : width k a j (row a j) = min k (column a j) := by
  unfold width row column
  split_ifs <;> omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Square
