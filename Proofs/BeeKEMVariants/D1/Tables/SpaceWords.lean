module

public import Proofs.BeeKEMVariants.D1.Tables.SpacePrefix

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

def ptrWidth (Q M : ℕ) := Nat.clog 2 (1 + Q + Q*(M+1))

def number : Symbol Q M → ℕ
  | .inl i => 1+i
  | .inr a => 1+Q+a.val

def pointer (p : Symbol Q M) : Fin (2^ptrWidth Q M) :=
  ⟨number p % (2^ptrWidth Q M),Nat.mod_lt _ (by positivity)⟩

def recover (Q M : ℕ) (i : Fin (2^ptrWidth Q M)) : Option (Symbol Q M) :=
  if i.val = 0 then none else
  if i.val ≤ Q then some (.inl (i.val-1)) else
  if h : i.val-(1+Q) < Q*(M+1) then some (.inr ⟨i.val-(1+Q),h⟩) else none

theorem expand {own : Finset (Fin Q)} {es : Finset (Edge Q M)}
    {w : Node (Symbol Q M)} (ok : Uses own es w) :
    recover Q M (pointer (D1Path.label w)) = some (D1Path.label w) := by
  have width : 1+Q+Q*(M+1) ≤ 2^ptrWidth Q M := Nat.le_pow_clog (by decide) _
  cases w with
  | leaf u =>
    cases u with
    | inr => contradiction
    | inl i =>
      obtain ⟨a,_,rfl⟩ := ok
      have exact : 1+a.val < 2^ptrWidth Q M := by omega
      simp only [recover,pointer,number,D1Path.label,Nat.mod_eq_of_lt exact]
      rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  | fork u a b =>
    cases u with
    | inl => contradiction
    | inr j =>
      have exact : 1+Q+j.val < 2^ptrWidth Q M := by omega
      simp only [recover,pointer,number,D1Path.label,Nat.mod_eq_of_lt exact]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),dite_eq_left (by omega)]
      simp

variable (e : ℕ → Fin Q)

theorem word_sizes (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed s) :
    (∀ row ∈ headTable tr e n s, recover Q M (pointer row.2) = some row.2) ∧
    (∀ row ∈ edges tr e n s, recover Q M (pointer row.2.1) = some row.2.1 ∧
      recover Q M (pointer row.2.2) = some row.2.2) := by
  constructor
  · intro row hr
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hr
    exact expand (roots tr e le sub closed mem)
  intro row hr
  obtain ⟨⟨i,p⟩,mem,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hi,dirty⟩ := Finset.mem_sigma.mp mem
  change i ∈ s at hi
  have hp : p ∈ parents ((tr.base n).book i).n := (dirty_in tr le (sub hi)).1 dirty
  obtain ⟨_,_⟩ := Finset.mem_Ico.mp hp
  exact ⟨expand (used tr e le sub closed (i := i) hi (k := 2*p) (by omega) (by omega)),
    expand (used tr e le sub closed (i := i) hi (k := 2*p+1) (by omega) (by omega))⟩

theorem address_width (Q M : ℕ) :
    1 + Q + Q*(M+1) ≤ 2^ptrWidth Q M ∧
    D1Access.indexSpace Q M + 1 ≤ 2^Nat.clog 2 (D1Access.indexSpace Q M + 1) :=
  ⟨Nat.le_pow_clog (by decide) _,Nat.le_pow_clog (by decide) _⟩

end BeeKEMVariants.Dynamic.Space
