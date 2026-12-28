module

public import Proofs.BeeKEM.PPT.Frontier.Channel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open TreeStack (size_pair size_unary)

def pairBudget (a b : Nat) := 2*a + 1 + b
def listBudget (n b : Nat) := n * (2*b + 1)
def viewBudget (Q : Nat) := listBudget (Q+2) (Q+2)

theorem pairBudget_le {u v : Word} {a b : Nat} (hu : u.length ≤ a) (hv : v.length ≤ b) :
    (pair u v).length ≤ pairBudget a b := by
  rw [size_pair, pairBudget]
  omega

theorem listBudget_le {n b : Nat} {xs : List Word}
    (hn : xs.length ≤ n) (he : ∀ x ∈ xs, x.length ≤ b) :
    (encList encBits xs).length ≤ listBudget n b :=
  (length_encList_le encBits xs he).trans (Nat.mul_le_mul_right _ hn)

theorem tabBudget_le {n b : Nat} {f : Nat → Word} (h : ∀ i, i < n → (f i).length ≤ b) :
    (tab n f).length ≤ listBudget n b := by
  apply listBudget_le (by simp)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact h i (List.mem_range.mp hi)

theorem arrBudget_le {n b : Nat} {f : Fin n → Word} (h : ∀ i, (f i).length ≤ b) :
    (arr f).length ≤ listBudget n b := by
  apply listBudget_le (by simp)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem viewBudget_le {s : View} (h : ∀ i ∈ s, i < Q+2) :
    (viewCode s).length ≤ viewBudget Q := by
  have sub : s ⊆ Finset.range (Q+2) := fun i hi ↦ Finset.mem_range.mpr (h i hi)
  have n := Finset.card_le_card sub
  rw [Finset.card_range] at n
  have k : (s.sort (· ≤ ·)).length ≤ Q+2 := by rwa [Finset.length_sort]
  apply le_trans _ (Nat.mul_le_mul_right _ k)
  apply length_encList_le
  intro i hi
  rw [size_unary]
  exact (h i ((Finset.mem_sort _).mp hi)).le

def ledgerBound (M Q N : Nat) :=
  pairBudget (pairBudget (pairBudget M N) (pairBudget (Q+2) (viewBudget Q)))
    (pairBudget (pairBudget (listBudget (Q+2) (viewBudget Q)) (listBudget (Q+2) M))
      (pairBudget (listBudget (Q+2) N) (listBudget (M+1) (viewBudget Q))))

theorem groupCode_length (W : Wire P) (z Q N : Nat) (g : Public.Group (User M) (P z))
    (le : g.rank ≤ Q+2) (init : (W.pk z g.net.initial).length ≤ N)
    (msgs : ∀ i, i < Q+2 → (msgCode W z (g.net.msg i)).length ≤ N) :
    (groupCode W z Q g).length ≤ ledgerBound M Q N := by
  have user (x : User M) : (unaryWord x.val).length ≤ M := by
    rw [unaryWord_length]
    exact Nat.le_of_lt_succ x.isLt
  refine pairBudget_le (pairBudget_le (pairBudget_le (user _) init)
    (pairBudget_le (by rwa [unaryWord_length]) (viewBudget_le (seen_bound Q g le))))
    (pairBudget_le (pairBudget_le (tabBudget_le ?_) (tabBudget_le fun _ _ ↦ user _))
      (pairBudget_le (tabBudget_le msgs) (arrBudget_le fun x ↦
        viewBudget_le (inbox_bound Q g le x))))
  intro i hi
  exact viewBudget_le fun j hj ↦ (g.net.dag.ranked hj).trans hi

theorem ledgerBound_mono {M Q N m q n : Nat} (hm : M ≤ m) (hq : Q ≤ q) (hn : N ≤ n) :
    ledgerBound M Q N ≤ ledgerBound m q n := by
  unfold ledgerBound viewBudget pairBudget listBudget
  gcongr

@[fun_prop] theorem ledgerBound_time {m q n : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun arg ↦ ledgerBound (m arg) (q arg) (n arg)) enc encUnary := by
  unfold ledgerBound viewBudget pairBudget listBudget
  fun_prop

theorem usedCode_length (s : Finset (User M × Nat)) :
    (usedCode Q s).length ≤ listBudget (M+1) (listBudget (Q+4) 1) := by
  apply arrBudget_le
  intro x
  apply tabBudget_le
  intro i _
  cases decide ((x,i) ∈ s) <;> decide

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
