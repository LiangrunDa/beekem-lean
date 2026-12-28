module

public import Proofs.BeeKEM.Security.PhasePartition
public import Proofs.BeeKEM.Security.PhaseTelescopeUniform
public import Proofs.BeeKEM.Security.PhaseCostFamily
public import Proofs.BeeKEM.Security.PhaseCostScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open Cost (Tick)
open IdealSecret Wide
open Wide.Select.Meter (Actor)

structure Segment (Q : Nat) where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  limit : hi ≤ Q

variable {Q N q n : Nat}

def segment (J : Partition Q N) (i : Fin N) : Segment Q :=
  ⟨J.left i,J.right i,J.ord i,J.le i⟩

def Segment.front (j : Segment Q) (p : Fin Q → Bits n) : Fin j.lo → Bits n :=
  Phase.truncate (j.ordered.trans j.limit) p

structure Schedule (J : Partition Q N) where
  load : Fin N → Tick (Segment Q)
  correct : ∀ i, (load i).value = segment J i

def Schedule.Within {J : Partition Q N} (R : Schedule J) (b : Nat) :=
  ∀ i, (R.load i).steps ≤ b

def singles (q : Nat) : Schedule (Partition.singles q) where
  load i := ⟨⟨i.val,i.val+1,Nat.le_succ _,i.isLt⟩,4⟩
  correct _ := rfl

theorem singles_within (q : Nat) : (singles q).Within 4 := fun _ ↦ le_rfl

def whole (Q : Nat) : Schedule (Partition.whole Q) where
  load _ := ⟨⟨0,Q,Nat.zero_le _,le_rfl⟩,2⟩
  correct _ := by simp [segment,Partition.left,Partition.right,Partition.whole]

theorem whole_within (Q : Nat) : (whole Q).Within 2 := fun _ ↦ le_rfl

def endpoints (J : Partition Q N) (xs : Array (Segment Q))
    (len : xs.size = N) (ok : ∀ i : Fin N, xs[i.val]'(by omega) = segment J i) :
    Schedule J where
  load i := ⟨xs[i.val]'(by omega),3⟩
  correct := ok

theorem endpoints_within (J : Partition Q N) (xs : Array (Segment Q))
    (len : xs.size = N) (ok : ∀ i : Fin N, xs[i.val]'(by omega) = segment J i) :
    (endpoints J xs len ok).Within 3 := fun _ ↦ le_rfl

variable {U σ : Type} [DecidableEq U] {P : Suite} {u : Nat}

def focus (k : Nat) (j : Segment Q) (p : Fin Q → Bits n)
    (A : Actor U (Answer U P n) σ) := wrap k j.hi (j.front p) A

theorem focus_value (k : Nat) (J : Partition Q N) (i : Fin N)
    (p : Fin Q → Bits n) (A : Actor U (Answer U P n) σ) :
    (focus k (segment J i) p A).player Q =
      Phase.player k (J.right i) (Phase.truncate ((J.ord i).trans (J.le i)) p) (A.player Q) :=
  player _ _ _ A _

theorem focus_within (k : Nat) (j : Segment Q) (p : Fin Q → Bits n)
    (A : Actor U (Answer U P n) σ) (cheap : A.Within Q u) :
    (focus k j p A).Within Q (price Q u 9) :=
  within _ _ _ _ cheap

theorem focus_cap (k : Nat) (j : Segment Q) (p : Fin Q → Bits n)
    (A : Actor U (Answer U P n) σ) :
    (focus (cap Q k) j p A).player Q = (focus k j p A).player Q := by
  rw [focus,focus,player,player,← player_cap _ _ _ (A.queryBound _)]

end Proofs.BeeKEM.Security.Live.Phase.Meter
