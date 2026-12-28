module

public import Proofs.BeeKEMVariants.D1.History.LocalReady
public import Mathlib.Data.List.ProdSigma

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

abbrev Input (r w : ℕ) := Fin r → Finset (Fin w)

theorem exchange_family (w r : ℕ) :
    ∃ d : Schedule (people w r), ∀ p : Exchange (Input r w),
      (∀ X Y, p.accept X Y = true ↔
        Accepted (Ledger.init (people w r).root) (d.requests X Y)) →
      ∃ X, p.accept X X = true ∧
        Accepted (Ledger.init (people w r).root) (d.requests X X) ∧
        (∀ i, (d.endpoint X X i).allowed) ∧
        (execute (people w r) (d.requests X X)).hist.seen.card = 1+4*w+7*r ∧
        (∀ qs, List.IsPrefix qs (d.requests X X) → Small (execute (people w r) qs).hist) ∧
        w*r ≤ (p.trace X X).length := by
  obtain ⟨d,all⟩ := family w r
  refine ⟨d,?_⟩
  intro p ok
  obtain ⟨X,_,largest⟩ := Finset.exists_max_image Finset.univ
    (fun X : Input r w ↦ (p.trace X X).length) ⟨fun _ ↦ ∅,Finset.mem_univ _⟩
  have sub (A B : Input r w) : p.accept A B = true ↔ ∀ i, A i ⊆ B i :=
    (ok A B).trans (all A B).2.1
  have yes := (sub X X).mpr (fun _ ↦ Finset.Subset.refl _)
  exact ⟨X,yes,(ok _ _).mp yes,
    fun i ↦ ((all X X).1 i).mpr (Finset.Subset.refl _),
    (all X X).2.2.1,(all X X).2.2.2,p.all sub (fun A ↦ largest A (Finset.mem_univ _))⟩

theorem Schedule.exchange {p : Population U w r} (d : Schedule p)
    (protocol : Exchange (Input r w))
    (correct : ∀ X Y, protocol.accept X Y = true ↔ ∀ i, (d.endpoint X Y i).allowed) :
    ∃ X, Accepted (Ledger.init p.root) (d.requests X X) ∧
      (execute p (d.requests X X)).hist.seen.card = 1+4*w+7*r ∧
      (∀ qs, List.IsPrefix qs (d.requests X X) → Small (execute p qs).hist) ∧
      w*r ≤ (protocol.trace X X).length := by
  obtain ⟨X,_,largest⟩ := Finset.exists_max_image Finset.univ
    (fun X : Input r w ↦ (protocol.trace X X).length) ⟨fun _ ↦ ∅,Finset.mem_univ _⟩
  exact ⟨X,(d.allowed_iff X X).mpr (fun _ ↦ Finset.Subset.refl _),
    d.count_seen X X,fun _ pre ↦ d.prefix_small X X pre,
    protocol.ledger d.endpoint correct (fun A ↦ largest A (Finset.mem_univ _))⟩

def table : List (Fin r × Fin w) → (Input r w → Bool) → Exchange (Input r w)
  | [], test => .stop test
  | (i,j) :: tail, test =>
    .send true (fun X ↦ decide (j ∈ X i))
      (fun bit ↦ table tail (fun Y ↦ test Y && (!bit || decide (j ∈ Y i))))

theorem table_length (cells : List (Fin r × Fin w)) (test : Input r w → Bool)
    (X Y : Input r w) : ((table cells test).trace X Y).length = cells.length := by
  induction cells generalizing test with
  | nil => rfl
  | cons c cells ih =>
    obtain ⟨i,j⟩ := c
    rw [table,Exchange.trace,List.length_cons,List.length_cons,ih]

theorem table_iff (cells : List (Fin r × Fin w)) (test : Input r w → Bool)
    (X Y : Input r w) :
    (table cells test).accept X Y = true ↔
      test Y = true ∧ ∀ c ∈ cells, c.2 ∈ X c.1 → c.2 ∈ Y c.1 := by
  induction cells generalizing test with
  | nil => simp [table,Exchange.accept]
  | cons c cells ih =>
    obtain ⟨i,j⟩ := c
    rw [table,Exchange.accept,ih,List.forall_mem_cons]
    simp [Exchange.signal,and_assoc,imp_iff_not_or]

def sendChoices (r w : ℕ) : Exchange (Input r w) :=
  table ((List.finRange r) ×ˢ (List.finRange w)) (fun _ ↦ true)

theorem Schedule.sendChoices_exact {p : Population U w r} (d : Schedule p) (X Y : Input r w) :
    ((sendChoices r w).accept X Y = true ↔ Accepted (Ledger.init p.root) (d.requests X Y)) ∧
    ((sendChoices r w).trace X Y).length = w*r := by
  rw [sendChoices,table_iff,table_length,d.allowed_iff]
  constructor
  · constructor
    · exact fun h i j mem ↦ h.2 (i,j) (by simp) mem
    exact fun all ↦ ⟨rfl,fun c _ hit ↦ all c.1 hit⟩
  simp [List.length_product,Nat.mul_comm]

end BeeKEMVariants.Dynamic.D1LocalReady
