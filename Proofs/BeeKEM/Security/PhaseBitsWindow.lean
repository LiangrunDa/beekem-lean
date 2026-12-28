module

public import Proofs.BeeKEM.Security.PhaseBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open IdealSecret Finset

variable {U : Type} {P : Suite} {n k lo hi d j r : Nat}
    {a : Play U P n} {A : Player U P n} {fee : Nat → Nat}

theorem WindowCost.increase (ok : WindowCost lo hi a j d) (le : d ≤ r) :
    WindowCost lo hi a j r := by
  cases a with
  | stop => trivial
  | ask req next =>
    intro y
    obtain ⟨b,lt,read,more⟩ := ok y
    refine ⟨b,lt.trans le,?_,more⟩
    intro u c z h eq low top
    obtain ⟨s,cost,same⟩ := read u c z h eq low top
    exact ⟨s,cost.trans le,same⟩

theorem ReadsWindow.increase (ok : ReadsWindow A lo hi d) (le : d ≤ r) :
    ReadsWindow A lo hi r := fun y ↦ (ok y).increase le

def Indexed (fee : Nat → Nat) (lo hi : Nat) : Play U P n → Nat → Prop
  | .stop _, _ => True
  | .ask req next, j =>
    (∀ u c z, req = .challenge u c → lo ≤ j → j < hi →
      ∃ s : Finset (Fin n), s.card ≤ fee j ∧
        ∀ w : Bits n, (∀ i ∈ s, w i = z i) →
          next (.inr (some w)) = next (.inr (some z))) ∧
    ∀ y, Indexed fee lo hi (next y) (j+req.cost)

def ReadsIndexed (A : Player U P n) (lo hi : Nat) (fee : Nat → Nat) : Prop :=
  ∀ y, Indexed fee lo hi (A y) 0

theorem Each.indexed (ok : Each d a) (lo hi j : Nat) :
    Indexed (fun _ ↦ d) lo hi a j := by
  induction a generalizing j with
  | stop => trivial
  | ask req next ih =>
    exact ⟨fun u c z eq _ _ ↦ ok.1 u c z eq, fun y ↦ ih y (ok.2 y) _⟩

theorem Indexed.window (ok : Indexed fee lo hi a j) :
    WindowCost lo hi a j (∑ i ∈ Ico (max lo j) hi, fee i) := by
  induction a generalizing j with
  | stop => trivial
  | ask req next ih =>
    intro y
    refine ⟨_,sum_le_sum_of_subset (Ico_subset_Ico
      (max_le_max_left lo (Nat.le_add_right j req.cost)) le_rfl),?_,ih y (ok.2 y)⟩
    intro u c z eq _ low top
    obtain ⟨s,le,same⟩ := ok.1 u c z eq low top
    refine ⟨s,?_,same⟩
    subst req
    have split : Ico j hi = insert j (Ico (j+1) hi) := by
      ext i
      simp only [mem_Ico, mem_insert]
      omega
    rw [Request.cost,max_eq_right low,max_eq_right (low.trans (Nat.le_succ _)),split,
      sum_insert (by simp)]
    exact Nat.add_le_add_right le _

theorem ReadsIndexed.window (ok : ReadsIndexed A lo hi fee) :
    ReadsWindow A lo hi (∑ i ∈ Ico lo hi, fee i) := by
  intro y
  simpa only [Nat.max_zero] using (ok y).window

variable [DecidableEq U]

theorem ReadsIndexed.transfer (ok : ReadsIndexed A lo hi fee) (k : Nat) (p : Fin lo → Bits n) :
    Public.ReadsBits (player k hi p A) (∑ i ∈ Ico lo hi, fee i) :=
  ok.window.transfer k p

theorem ReadsIndexed.upto (ok : ReadsIndexed A lo hi fee) (k : Nat) (p : Fin lo → Bits n)
    (bound : ∑ i ∈ Ico lo hi, fee i ≤ d) :
    Public.ReadsBits (player k hi p A) d :=
  (ok.window.increase bound).transfer k p

theorem ReadsEach.upto (ok : ReadsEach A d) (k hi : Nat) (p : Fin lo → Bits n)
    (bound : hi-lo ≤ r) : Public.ReadsBits (player k hi p A) (r*d) :=
  ((ok.between lo hi).increase (Nat.mul_le_mul_right d bound)).transfer k p

theorem ReadsEach.sized (ok : ReadsEach A d) (k hi : Nat) (p : Fin lo → Bits n)
    (bound : (hi-lo)*d ≤ r) : Public.ReadsBits (player k hi p A) r :=
  ((ok.between lo hi).increase bound).transfer k p

end Proofs.BeeKEM.Security.Live.Phase
