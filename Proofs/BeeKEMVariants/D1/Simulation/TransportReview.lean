module

public import Proofs.BeeKEMVariants.D1.Protocol.Ledger
public import Proofs.BeeKEMVariants.D1.Protocol.Threshold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace BeeKEMVariants.Dynamic.TransportReview

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

section Ready

variable {U : Type} [DecidableEq U] {s : Ledger.State U}
    {x y : U} {i k : ℕ}

theorem ordinary (index : s.index x k = some i) (known : i ∈ s.hist.seen)
    (fresh : i ∉ s.hist.inbox y) (rot : s.hist.event i = .update x)
    (active : Active s.hist.dag s.hist.event (s.hist.inbox y) y)
    (never : Threshold.removals s.hist.event (s.hist.inbox y) y = ∅) :
    Ledger.delivery s x k y = some i ↔ s.hist.dag.past i ⊆ s.hist.inbox y := by
  rw [Ledger.delivery_iff,Policy.ready]
  simp only [index,known,fresh,not_false_eq_true,and_self,decide_true,true_and,
    Policy.live,rot,Policy.invited,Policy.removed,Bool.and_false,Bool.false_and,
    Bool.or_false,Bool.and_eq_true,decide_eq_true_eq,Policy.active_iff]
  refine ⟨And.right,fun sub ↦ ⟨?_,sub⟩⟩
  have same : s.hist.inbox y ∪ s.hist.dag.atEvent i = insert i (s.hist.inbox y) := by
    rw [DAG.atEvent,Finset.union_insert,Finset.union_eq_left.mpr sub]
  rw [same,Threshold.update_iff (s.hist.localClosed y) fresh sub rot]
  exact ⟨active,(Threshold.tau_zero.mpr never).le.trans (Nat.zero_le _)⟩

theorem selection {w : ℕ} {K : View} {X Y : Finset (Fin w)} {u : Fin w ↪ ℕ}
    (index : s.index x k = some i) (known : i ∈ s.hist.seen)
    (fresh : i ∉ s.hist.inbox y) (rot : s.hist.event i = .update x)
    (active : Active s.hist.dag s.hist.event (s.hist.inbox y) y)
    (never : Threshold.removals s.hist.event (s.hist.inbox y) y = ∅)
    (free : ∀ j, u j ∉ K) (past : s.hist.dag.past i = K ∪ X.map u)
    (box : s.hist.inbox y = K ∪ Y.map u) :
    Ledger.delivery s x k y = some i ↔ X ⊆ Y := by
  rw [ordinary index known fresh rot active never,past,box]
  constructor
  · intro sub j hj
    have h := sub (Finset.mem_union_right K (Finset.mem_map_of_mem u hj))
    exact (Finset.mem_map' u).mp ((Finset.mem_union.mp h).resolve_left (free j))
  exact fun h ↦ Finset.union_subset_union (Finset.Subset.refl _) (Finset.map_subset_map.mpr h)

end Ready

inductive Exchange (X : Type) where
  | stop (accept : X → Bool)
  | send (left : Bool) (msg : X → Bool) (next : Bool → Exchange X)

namespace Exchange

variable {X : Type}

def signal (left : Bool) (msg : X → Bool) (x y : X) := msg (if left then x else y)

def accept : Exchange X → X → X → Bool
  | .stop f, _, y => f y
  | .send left f next, x, y => (next (signal left f x y)).accept x y

def trace : Exchange X → X → X → List Bool
  | .stop _, _, _ => []
  | .send left f next, x, y =>
    let bit := signal left f x y
    bit :: (next bit).trace x y

def digit (v : List Bool) (i : ℕ) := v[i]?.getD false

theorem splice (p : Exchange X) (x y a b : X) {B : ℕ}
    (short : (p.trace x y).length ≤ B)
    (same : ∀ j < B, digit (p.trace x y) j = digit (p.trace a b) j) :
    p.accept x b = p.accept a b := by
  induction p generalizing B with
  | stop => rfl
  | send left f next ih =>
    rw [trace,List.length_cons] at short
    cases B with
    | zero => omega
    | succ n =>
      have eq := same 0 (Nat.zero_lt_succ n)
      simp [trace,digit] at eq
      have cross : signal left f x b = signal left f a b := by
        cases left
        · rfl
        · exact eq
      rw [accept,accept,cross]
      apply ih (signal left f a b) (B := n)
      · rw [← eq]
        exact Nat.le_of_succ_le_succ short
      intro j h
      simpa only [trace,digit,List.getElem?_cons_succ,eq] using
        same (j+1) (Nat.succ_lt_succ h)

theorem count [Fintype X] (p : Exchange X) {B : ℕ}
    (complete : ∀ x, p.accept x x = true)
    (antisymm : ∀ x y, p.accept x y = true → p.accept y x = true → x = y)
    (short : ∀ x, (p.trace x x).length ≤ B) :
    Fintype.card X ≤ 2^B := by
  let code := fun (x : X) (j : Fin B) ↦ digit (p.trace x x) j.val
  have inj : Function.Injective code := by
    intro x y same
    exact antisymm x y ((p.splice x x y y (short x)
      (fun j hj ↦ congrFun same ⟨j,hj⟩)).trans (complete y))
      ((p.splice y y x x (short y)
        (fun j hj ↦ congrFun same.symm ⟨j,hj⟩)).trans (complete x))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

theorem all {r w B : ℕ} (p : Exchange (Fin r → Finset (Fin w)))
    (ok : ∀ x y, p.accept x y = true ↔ ∀ t, x t ⊆ y t)
    (short : ∀ x, (p.trace x x).length ≤ B) :
    w*r ≤ B := by
  have bound := p.count (fun x ↦ (ok x x).mpr (fun _ ↦ Finset.Subset.refl _))
    (fun x y h g ↦ funext fun j ↦ Finset.Subset.antisymm ((ok x y).mp h j) ((ok y x).mp g j))
    short
  simp only [Fintype.card_fun,Fintype.card_finset,Fintype.card_fin,← pow_mul] at bound
  exact (pow_le_pow_iff_right₀ (show 1 < (2 : ℕ) by decide)).mp bound

theorem fixed {r w k B : ℕ} (p : Exchange (Fin r → {s : Finset (Fin w) // s.card = k}))
    (ok : ∀ x y, p.accept x y = true ↔ ∀ t, (x t).val ⊆ (y t).val)
    (short : ∀ x, (p.trace x x).length ≤ B) :
    (w.choose k)^r ≤ 2^B := by
  have bound := p.count (fun x ↦ (ok x x).mpr (fun _ ↦ Finset.Subset.refl _))
    (fun x y h g ↦ funext fun j ↦ Subtype.ext
      (Finset.Subset.antisymm ((ok x y).mp h j) ((ok y x).mp g j))) short
  simpa only [Fintype.card_fun,Fintype.card_finset_len,Fintype.card_fin] using bound

theorem middle (w : ℕ) : 2^w ≤ (w+1) * w.choose (w/2) := by
  rw [← Nat.sum_range_choose]
  exact (Finset.sum_le_sum (s := Finset.range (w+1)) (fun i _ ↦ Nat.choose_le_middle i w)).trans
    (by simp)

end Exchange
end BeeKEMVariants.Dynamic.TransportReview
